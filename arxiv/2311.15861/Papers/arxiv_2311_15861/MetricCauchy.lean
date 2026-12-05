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

public import Papers.arxiv_2311_15861.Admissibility
public import Papers.arxiv_2311_15861.MetricSpace

import TauCeti.Computability.Primrec.List

/-!
# Cauchy Representation and Positive Equivalence Theorems for Computable Metric Spaces

This module formalizes the Cauchy representation `cauchyRep` of a non-necessarily effectively
separable computable metric space, the canonical computable metric space structure on `ℝ` and its
subbasis `gammaSubbasis` of open rational intervals, and all positive computable translation and
equivalence results from Section 2.6, Section 5, and the `ℝ`-embedding setup of Section 5.1 of
Emmanuel Rauzy, *Multi-representation associated to the numbering of a subbasis and formal
inclusion relations* (`arXiv:2311.15861`, Logical Methods in Computer Science 21(3):29, 2025),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_15861.ComputableMetricSpace.cauchyRep`: the Cauchy representation `ρ_Cau`
  of any computable metric space `M`, together with `cauchyRep_apply_def`, `dom_cauchyRep_iff`,
  `mem_cauchyRep_iff`, and `dist_pt_le_of_mem_cauchyRep`.
- `Papers.arxiv_2311_15861.realComputableMetricSpace`,
  `Papers.arxiv_2311_15861.cauchyRep_real_computablyEquiv_cauchyRepReal`,
  `Papers.arxiv_2311_15861.gammaSubbasis`, and
  `Papers.arxiv_2311_15861.rhoMin_gammaSubbasis_computablyEquiv_cauchyRepReal`: computable metric
  space on `ℝ`, its equivalence with `Computability.cauchyRepReal`, and equivalence with `rhoMin`
  of the rational open-interval subbasis `gammaSubbasis`.
- `Papers.arxiv_2311_15861.ComputableMetricSpace.cauchyRep_computablyTranslates_rhoMin`
  (Proposition 5.2), `rhoMax_computablyTranslates_cauchyRep` (Proposition 5.4),
  `IsEffectivelySeparable.cauchyRep_computablyEquiv_rhoMax` (Proposition 5.5), and
  `cauchyRep_computablyEquiv_rhoStrong` / `cauchyRep_computablyEquiv_rhoSubStrong`
  (Proposition 5.7).

## Source correspondence

- `NoteRPZ.tex` Section 2.6 (`subsec:Computable-metric-spaces`, L830–835) and Section 5
  (`sec:Metric-spaces-and`, L1042–1232, Propositions 5.2, 5.4, 5.5, and 5.7, plus `γ` on `ℝ` at
  L1098–1128).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2311_15861

open Weihrauch Computability
open scoped Topology

private abbrev encodeRat (q : ℚ) : ℕ := @Encodable.encode ℚ Primcodable.toEncodable q

private theorem ofNat_encodeRat (q : ℚ) : Denumerable.ofNat ℚ (encodeRat q) = q :=
  Denumerable.ofNat_encode q

private theorem list_getD_eq_getElem {α : Type*} {l : List α} {i : ℕ} (hi : i < l.length) (a : α) :
    l.getD i a = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

private theorem computable_decide_of_computablePred {α : Type*} [Primcodable α] {p : α → Prop}
    [DecidablePred p] (hp : ComputablePred p) :
    Computable fun a ↦ decide (p a) := by
  obtain ⟨b, hb, hbeq⟩ := ComputablePred.computable_iff.mp hp
  exact hb.of_eq fun a ↦ by
    have ha : p a = (b a = true) := congrFun hbeq a
    cases hba : b a
    · exact (decide_eq_false (by rw [ha, hba]; exact Bool.false_ne_true)).symm
    · exact (decide_eq_true (by rw [ha, hba])).symm

private theorem computable_decide_rat_lt :
    Computable fun p : ℚ × ℚ ↦ decide (p.1 < p.2) :=
  computable_decide_of_computablePred computablePred_rat_lt

private theorem computable_decide_rat_le :
    Computable fun p : ℚ × ℚ ↦ decide (p.1 ≤ p.2) :=
  computable_decide_of_computablePred computablePred_rat_le

private theorem computable_rat_max : Computable₂ (max : ℚ → ℚ → ℚ) := by
  refine Computable₂.mk <| (Computable.cond (computable_decide_rat_le.comp Computable.id)
    Computable.snd Computable.fst).of_eq fun ⟨a, b⟩ ↦ ?_
  by_cases hab : a ≤ b
  · simp [hab]
  · simp [hab, le_of_not_ge hab]

private theorem computable_rat_min : Computable₂ (min : ℚ → ℚ → ℚ) := by
  refine Computable₂.mk <| (Computable.cond (computable_decide_rat_le.comp Computable.id)
    Computable.fst Computable.snd).of_eq fun ⟨a, b⟩ ↦ ?_
  by_cases hab : a ≤ b
  · simp [hab]
  · simp [hab, le_of_not_ge hab]

private def firstNatCode (P : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let ih := firstNatCode P k
    bif decide (ih = 0) then (bif P k then k + 1 else 0) else ih

private def firstNat? (P : ℕ → Bool) (n : ℕ) : Option ℕ :=
  let c := firstNatCode P n
  bif decide (c = 0) then none else some (c - 1)

private theorem firstNatCode_congr {P Q : ℕ → Bool} {n : ℕ}
    (hPQ : ∀ i < n, P i = Q i) : firstNatCode P n = firstNatCode Q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [firstNatCode]
    rw [ih fun i hi ↦ hPQ i (Nat.lt_succ_of_lt hi), hPQ n (Nat.lt_succ_self n)]

private theorem firstNatCode_mono {P Q : ℕ → Bool} {n m k : ℕ}
    (hmn : n ≤ m) (hPQ : ∀ i < n, Q i = P i) (hk : firstNatCode P n = k + 1) :
    firstNatCode Q m = k + 1 := by
  have hn : firstNatCode Q n = k + 1 := by
    rw [firstNatCode_congr hPQ]; exact hk
  induction m, hmn using Nat.le_induction with
  | base => exact hn
  | succ m _ ih =>
    dsimp only [firstNatCode]
    rw [ih]
    simp

private theorem firstNat?_mono {P Q : ℕ → Bool} {n m k : ℕ}
    (hmn : n ≤ m) (hPQ : ∀ i < n, Q i = P i) (hk : firstNat? P n = some k) :
    firstNat? Q m = some k := by
  dsimp only [firstNat?] at hk ⊢
  by_cases hc : firstNatCode P n = 0
  · simp [hc] at hk
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hc
    have hQm : firstNatCode Q m = j + 1 := firstNatCode_mono hmn hPQ hj
    rw [hj] at hk
    simp only [Nat.succ_ne_zero, decide_false, Bool.cond_false, Option.some.injEq] at hk
    subst hk
    simp [hQm]

private theorem firstNatCode_eq_succ_spec {P : ℕ → Bool} {n j : ℕ}
    (hj : firstNatCode P n = j + 1) : j < n ∧ P j = true := by
  induction n with
  | zero => simp [firstNatCode] at hj
  | succ n ih =>
    dsimp only [firstNatCode] at hj
    by_cases h0 : firstNatCode P n = 0
    · simp only [h0, decide_true, Bool.cond_true] at hj
      cases hPn : P n
      · simp [hPn] at hj
      · simp only [hPn, Bool.cond_true] at hj
        have hnj : n = j := by omega
        subst hnj
        exact ⟨Nat.lt_succ_self n, hPn⟩
    · simp only [h0, decide_false, Bool.cond_false] at hj
      obtain ⟨hjn, hPj⟩ := ih hj
      exact ⟨Nat.lt_succ_of_lt hjn, hPj⟩

private theorem exists_firstNat?_of_pos {P : ℕ → Bool} {i n : ℕ} (hi : i < n) (hPi : P i = true) :
    ∃ k < n, firstNat? P n = some k ∧ P k = true := by
  induction n with
  | zero => exact absurd hi (Nat.not_lt_zero _)
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hin | rfl
    · obtain ⟨k, hkn, hfk, hPk⟩ := ih hin
      exact ⟨k, Nat.lt_succ_of_lt hkn,
        firstNat?_mono (Nat.le_succ n) (fun _ _ ↦ rfl) hfk, hPk⟩
    · by_cases h0 : firstNatCode P i = 0
      · refine ⟨i, Nat.lt_succ_self i, ?_, hPi⟩
        simp [firstNat?, firstNatCode, h0, hPi]
      · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
        obtain ⟨hji, hPj⟩ := firstNatCode_eq_succ_spec hj
        refine ⟨j, Nat.lt_succ_of_lt hji, ?_, hPj⟩
        have hf : firstNat? P i = some j := by simp [firstNat?, hj]
        exact firstNat?_mono (Nat.le_succ i) (fun _ _ ↦ rfl) hf

private theorem firstNat?_eq_some_spec {P : ℕ → Bool} {n k : ℕ} (hk : firstNat? P n = some k) :
    k < n ∧ P k = true := by
  dsimp only [firstNat?] at hk
  by_cases hc : firstNatCode P n = 0
  · simp [hc] at hk
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hc
    rw [hj] at hk
    simp only [Nat.succ_ne_zero, decide_false, Bool.cond_false, Option.some.injEq] at hk
    have hkj : k = j := by omega
    subst hkj
    exact firstNatCode_eq_succ_spec hj

private theorem computable_firstNat? {α : Type*} [Primcodable α] {P : α → ℕ → Bool}
    (hP : Computable₂ P) :
    Computable fun p : α × ℕ ↦ firstNat? (P p.1) p.2 := by
  let stepRec : (α × ℕ) → (ℕ × ℕ) → ℕ := fun p q ↦
    bif decide (q.2 = 0) then (bif P p.1 q.1 then q.1 + 1 else 0) else q.2
  have hstepRec_comp : Computable₂ stepRec := by
    have heq0 : Computable fun q : (α × ℕ) × (ℕ × ℕ) ↦ decide (q.2.2 = 0) :=
      Primrec.eq.decide.to_comp.comp (Computable.snd.comp Computable.snd) (Computable.const 0)
    have hPstep : Computable fun q : (α × ℕ) × (ℕ × ℕ) ↦ P q.1.1 q.2.1 :=
      hP.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)
    have hbranch : Computable fun q : (α × ℕ) × (ℕ × ℕ) ↦
        bif P q.1.1 q.2.1 then q.2.1 + 1 else 0 :=
      Computable.cond hPstep (Computable.succ.comp (Computable.fst.comp Computable.snd))
        (Computable.const 0)
    exact (Computable.cond heq0 hbranch (Computable.snd.comp Computable.snd)).to₂
  have hrec_eq : ∀ (a : α) (n m : ℕ),
      Nat.rec 0 (fun y ih ↦ stepRec (a, m) (y, ih)) n = firstNatCode (P a) n := fun a n m ↦ by
    induction n with
    | zero => rfl
    | succ k ih => dsimp only [firstNatCode, stepRec]; rw [ih]
  have hrec : Computable fun p : α × ℕ ↦ firstNatCode (P p.1) p.2 :=
    (Computable.nat_rec (α := α × ℕ) Computable.snd (Computable.const 0) hstepRec_comp).of_eq
      fun ⟨a, n⟩ ↦ hrec_eq a n n
  have hdec : Computable fun p : α × ℕ ↦ decide (firstNatCode (P p.1) p.2 = 0) :=
    Primrec.eq.decide.to_comp.comp hrec (Computable.const 0)
  exact Computable.cond hdec (Computable.const none)
    (Computable.option_some.comp (Primrec.pred.to_comp.comp hrec))

private theorem exists_two_pow_neg_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, (2 : ℝ) ^ (-(k : ℤ)) < ε := by
  have htend : Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℤ))) Filter.atTop (𝓝 0) := by
    simpa only [zpow_neg, zpow_natCast, inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num)
  exact (htend.eventually (gt_mem_nhds hε)).exists

/-! ## Section 2.6: The Cauchy representation of a computable metric space -/

namespace ComputableMetricSpace

variable {X : Type*} [MetricSpace X]

/-- The Cauchy representation `ρ_Cau` of a computable metric space `M`: valid names are sequences
`p : ℕ → ℕ` in `M.numbering.dom` satisfying `dist (ν (p i)) (ν (p j)) < 2 ^ (-j)` for all
`j < i` and converging in `X`. -/
noncomputable def cauchyRep (M : ComputableMetricSpace X) : Representation X where
  toPFun p :=
    ⟨∃ hdom : ∀ k : ℕ, p k ∈ M.numbering.dom,
      (∀ i j : ℕ, j < i →
        dist (M.pt (p i) (hdom i)) (M.pt (p j) (hdom j)) < (2 : ℝ) ^ (-(j : ℤ))) ∧
      ∃ x : X, Filter.Tendsto (fun i ↦ M.pt (p i) (hdom i)) Filter.atTop (𝓝 x),
      fun hp ↦ Classical.choose hp.2.2⟩
  surjective x := by
    classical
    have hex : ∀ k : ℕ, ∃ n : ℕ, ∃ hn : n ∈ M.numbering.dom,
        dist (M.pt n hn) x < (2 : ℝ) ^ (-((k : ℤ) + 1)) := fun k ↦ by
      obtain ⟨y, hy_dense, hxy⟩ := Metric.mem_closure_iff.mp (M.dense x)
        ((2 : ℝ) ^ (-((k : ℤ) + 1))) (zpow_pos (by positivity) _)
      obtain ⟨n, hn, hny⟩ := M.numbering.exists_eval_eq ⟨y, hy_dense⟩
      have hpt : M.pt n hn = y := by
        rw [M.pt_def]
        exact congrArg Subtype.val hny
      exact ⟨n, hn, by rwa [hpt, dist_comm]⟩
    let p : ℕ → ℕ := fun k ↦ (hex k).choose
    have hdom : ∀ k : ℕ, p k ∈ M.numbering.dom := fun k ↦ (hex k).choose_spec.choose
    have hdist : ∀ k : ℕ, dist (M.pt (p k) (hdom k)) x < (2 : ℝ) ^ (-((k : ℤ) + 1)) :=
      fun k ↦ (hex k).choose_spec.choose_spec
    have hbound : ∀ i j : ℕ, j < i →
        dist (M.pt (p i) (hdom i)) (M.pt (p j) (hdom j)) < (2 : ℝ) ^ (-(j : ℤ)) := by
      intro i j hij
      have hle : (2 : ℝ) ^ (-((i : ℤ) + 1)) ≤ (2 : ℝ) ^ (-((j : ℤ) + 1)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hsum : (2 : ℝ) ^ (-((j : ℤ) + 1)) + (2 : ℝ) ^ (-((j : ℤ) + 1)) = (2 : ℝ) ^ (-(j : ℤ)) :=
        by
          have : (-(j : ℤ)) = (-((j : ℤ) + 1)) + 1 := by omega
          rw [this, zpow_add₀ (by norm_num), zpow_one, mul_two]
      calc
        dist (M.pt (p i) (hdom i)) (M.pt (p j) (hdom j))
            ≤ dist (M.pt (p i) (hdom i)) x + dist x (M.pt (p j) (hdom j)) :=
              dist_triangle _ x _
        _ = dist (M.pt (p i) (hdom i)) x + dist (M.pt (p j) (hdom j)) x := by rw [dist_comm x]
        _ < (2 : ℝ) ^ (-((i : ℤ) + 1)) + (2 : ℝ) ^ (-((j : ℤ) + 1)) :=
              add_lt_add (hdist i) (hdist j)
        _ ≤ (2 : ℝ) ^ (-((j : ℤ) + 1)) + (2 : ℝ) ^ (-((j : ℤ) + 1)) :=
              add_le_add hle le_rfl
        _ = (2 : ℝ) ^ (-(j : ℤ)) := hsum
    have htend : Filter.Tendsto (fun i ↦ M.pt (p i) (hdom i)) Filter.atTop (𝓝 x) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_two_pow_neg_lt hε
      refine ⟨N, fun i hi ↦ ?_⟩
      have hle : (2 : ℝ) ^ (-((i : ℤ) + 1)) ≤ (2 : ℝ) ^ (-(N : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      exact (hdist i).trans (hle.trans_lt hN)
    have hp : ∃ hdom : ∀ k : ℕ, p k ∈ M.numbering.dom,
        (∀ i j : ℕ, j < i →
          dist (M.pt (p i) (hdom i)) (M.pt (p j) (hdom j)) < (2 : ℝ) ^ (-(j : ℤ))) ∧
        ∃ x : X, Filter.Tendsto (fun i ↦ M.pt (p i) (hdom i)) Filter.atTop (𝓝 x) :=
      ⟨hdom, hbound, x, htend⟩
    refine ⟨p, Part.mem_mk_iff.mpr ⟨hp, ?_⟩⟩
    exact tendsto_nhds_unique (Classical.choose_spec hp.2.2) htend

/-- Definitional evaluation formula for `ComputableMetricSpace.cauchyRep`. -/
theorem cauchyRep_apply_def (M : ComputableMetricSpace X) (p : ℕ → ℕ) :
    M.cauchyRep p =
      ⟨∃ hdom : ∀ k : ℕ, p k ∈ M.numbering.dom,
        (∀ i j : ℕ, j < i →
          dist (M.pt (p i) (hdom i)) (M.pt (p j) (hdom j)) < (2 : ℝ) ^ (-(j : ℤ))) ∧
        ∃ x : X, Filter.Tendsto (fun i ↦ M.pt (p i) (hdom i)) Filter.atTop (𝓝 x),
        fun hp ↦ Classical.choose hp.2.2⟩ := by rfl

/-- Domain characterization for `ComputableMetricSpace.cauchyRep`. -/
@[grind =]
theorem dom_cauchyRep_iff (M : ComputableMetricSpace X) {p : ℕ → ℕ} :
    p ∈ M.cauchyRep.dom ↔
      ∃ hdom : ∀ k : ℕ, p k ∈ M.numbering.dom,
        (∀ i j : ℕ, j < i →
          dist (M.pt (p i) (hdom i)) (M.pt (p j) (hdom j)) < (2 : ℝ) ^ (-(j : ℤ))) ∧
        ∃ x : X, Filter.Tendsto (fun i ↦ M.pt (p i) (hdom i)) Filter.atTop (𝓝 x) := Iff.rfl

/-- Membership characterization for `ComputableMetricSpace.cauchyRep`. -/
@[simp, grind =]
theorem mem_cauchyRep_iff (M : ComputableMetricSpace X) {p : ℕ → ℕ} {x : X} :
    x ∈ M.cauchyRep p ↔
      ∃ hdom : ∀ k : ℕ, p k ∈ M.numbering.dom,
        (∀ i j : ℕ, j < i →
          dist (M.pt (p i) (hdom i)) (M.pt (p j) (hdom j)) < (2 : ℝ) ^ (-(j : ℤ))) ∧
        Filter.Tendsto (fun i ↦ M.pt (p i) (hdom i)) Filter.atTop (𝓝 x) := by
  rw [cauchyRep_apply_def, Part.mem_mk_iff]
  refine ⟨fun ⟨hp, hx⟩ ↦ ⟨hp.1, hp.2.1, hx ▸ Classical.choose_spec hp.2.2⟩,
    fun ⟨hdom, hbound, htend⟩ ↦ ?_⟩
  let hp : ∃ hdom : ∀ k : ℕ, p k ∈ M.numbering.dom,
      (∀ i j : ℕ, j < i →
        dist (M.pt (p i) (hdom i)) (M.pt (p j) (hdom j)) < (2 : ℝ) ^ (-(j : ℤ))) ∧
      ∃ x : X, Filter.Tendsto (fun i ↦ M.pt (p i) (hdom i)) Filter.atTop (𝓝 x) :=
    ⟨hdom, hbound, x, htend⟩
  exact ⟨hp, tendsto_nhds_unique (Classical.choose_spec hp.2.2) htend⟩

/-- Every coordinate `p k` of a `M.cauchyRep`-name lies in `M.numbering.dom`. -/
theorem mem_numbering_dom_of_mem_cauchyRep (M : ComputableMetricSpace X) {p : ℕ → ℕ} {x : X}
    (hx : x ∈ M.cauchyRep p) (k : ℕ) : p k ∈ M.numbering.dom :=
  (M.mem_cauchyRep_iff.mp hx).1 k

/-- Quantitative error bound for `M.cauchyRep`: if `x ∈ M.cauchyRep p`, then every approximant
`M.pt (p j) hj` lies within `2 ^ (-j)` of `x`. -/
theorem dist_pt_le_of_mem_cauchyRep (M : ComputableMetricSpace X) {p : ℕ → ℕ} {x : X}
    (hx : x ∈ M.cauchyRep p) (j : ℕ) (hj : p j ∈ M.numbering.dom) :
    dist (M.pt (p j) hj) x ≤ (2 : ℝ) ^ (-(j : ℤ)) := by
  obtain ⟨hdom, hbound, htend⟩ := M.mem_cauchyRep_iff.mp hx
  have hlim : Filter.Tendsto (fun i ↦ dist (M.pt (p i) (hdom i)) (M.pt (p j) hj))
      Filter.atTop (𝓝 (dist x (M.pt (p j) hj))) :=
    htend.dist tendsto_const_nhds
  rw [dist_comm]
  refine le_of_tendsto hlim ?_
  filter_upwards [Filter.eventually_gt_atTop j] with i hij
  exact (hbound i j hij).le

private theorem pt_eq_of_eq (M : ComputableMetricSpace X) {n m : ℕ} (h : n = m)
    (hn : n ∈ M.numbering.dom) (hm : m ∈ M.numbering.dom) :
    M.pt n hn = M.pt m hm := by
  subst h; rfl

end ComputableMetricSpace

/-! ## Canonical computable metric space on `ℝ` and rational-interval subbasis `γ` -/

private def realRatNumbering : Numbering (Set.range (Rat.cast : ℚ → ℝ)) where
  toPFun n := Part.some ⟨(Denumerable.ofNat ℚ n : ℝ), Denumerable.ofNat ℚ n, rfl⟩
  surjective := fun ⟨_, q, hq⟩ ↦
    ⟨encodeRat q, Part.mem_some_iff.mpr (Subtype.ext (by dsimp only; rw [ofNat_encodeRat, hq]))⟩

/-- Canonical computable metric space structure on `ℝ` using the dense set `ℚ ⊆ ℝ` with its
standard `Denumerable ℚ` numbering. -/
def realComputableMetricSpace : ComputableMetricSpace ℝ where
  denseSet := Set.range (Rat.cast : ℚ → ℝ)
  dense := dense_iff_closure_eq.mpr Rat.denseRange_cast.closure_range
  numbering := realRatNumbering
  dist_computable := by
    let req : List ℕ → ℕ → ℕ := fun _ _ ↦ 2
    let out : List ℕ → ℕ → ℕ := fun w _ ↦
      encodeRat |Denumerable.ofNat ℚ (w.getD 0 0) - Denumerable.ofNat ℚ (w.getD 1 0)|
    let F : (ℕ → ℕ) → (ℕ → ℕ) := fun w _ ↦
      encodeRat |Denumerable.ofNat ℚ (w 0) - Denumerable.ofNat ℚ (w 1)|
    have hout_comp : Computable₂ out :=
      (Computable.encode.comp
        (computable_rat_abs.comp
          (computable_rat_sub.comp
            ((Computable.ofNat ℚ).comp
              ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst (Computable.const 0)))
            ((Computable.ofNat ℚ).comp
              ((Primrec.list_getD (0 : ℕ)).to_comp.comp
                Computable.fst (Computable.const 1)))))).to₂
    have hF : IsType2Computable (fun w : ℕ → ℕ ↦ Part.some (F w)) :=
      IsType2Computable.of_req_out (Computable.const 2).to₂ hout_comp (fun _ _ _ _ _ ↦ rfl)
        (fun u v _ huv hlen ↦ by
          dsimp only [out]
          have h0u : 0 < u.length := by omega
          have h1u : 1 < u.length := by omega
          have h0v : 0 < v.length := lt_of_lt_of_le h0u huv.length_le
          have h1v : 1 < v.length := lt_of_lt_of_le h1u huv.length_le
          rw [list_getD_eq_getElem h0v 0, list_getD_eq_getElem h0u 0,
            list_getD_eq_getElem h1v 0, list_getD_eq_getElem h1u 0,
            huv.getElem h0u, huv.getElem h1u])
        (fun w _ ↦ ⟨2, le_rfl, by
          dsimp only [out, F]
          rw [getD_prefixWord w (by decide) 0, getD_prefixWord w (by decide) 0]⟩)
    refine isComputableMap_iff.mpr ⟨_, hF, isRealizer_lift_iff.mpr fun w p hp ↦ ?_⟩
    rw [Representation.mem_prod_iff] at hp
    obtain ⟨_, hn1, h1⟩ := realRatNumbering.mem_toRepresentation_iff.mp hp.1
    obtain ⟨_, hn2, h2⟩ := realRatNumbering.mem_toRepresentation_iff.mp hp.2
    have he1 : realRatNumbering.eval (evenSubseq w 0) hn1 =
        ⟨(Denumerable.ofNat ℚ (w 0) : ℝ), Denumerable.ofNat ℚ (w 0), rfl⟩ :=
      Part.mem_unique (realRatNumbering.eval_mem hn1) (Part.mem_some _)
    have he2 : realRatNumbering.eval (oddSubseq w 0) hn2 =
        ⟨(Denumerable.ofNat ℚ (w 1) : ℝ), Denumerable.ofNat ℚ (w 1), rfl⟩ :=
      Part.mem_unique (realRatNumbering.eval_mem hn2) (Part.mem_some _)
    have hp1 : p.1.1 = (Denumerable.ofNat ℚ (w 0) : ℝ) :=
      congrArg Subtype.val (h1.symm.trans he1)
    have hp2 : p.2.1 = (Denumerable.ofNat ℚ (w 1) : ℝ) :=
      congrArg Subtype.val (h2.symm.trans he2)
    refine ⟨F w, Part.mem_some _, mem_cauchyRepReal_of_abs_sub_le fun m ↦ ?_⟩
    have hdist : dist p.1.1 p.2.1 =
        ((|Denumerable.ofNat ℚ (w 0) - Denumerable.ofNat ℚ (w 1)| : ℚ) : ℝ) := by
      rw [hp1, hp2, Real.dist_eq, ← Rat.cast_sub, ← Rat.cast_abs]
    dsimp only [F]
    rw [ofNat_encodeRat, hdist, sub_self, abs_zero]
    exact (zpow_pos (by norm_num) _).le

private theorem realCMS_dom (n : ℕ) : n ∈ realComputableMetricSpace.numbering.dom :=
  (realComputableMetricSpace.numbering.mem_dom_iff).mpr
    (Part.dom_iff_mem.mpr ⟨_, Part.mem_some _⟩)

private theorem realCMS_pt (n : ℕ) (hn : n ∈ realComputableMetricSpace.numbering.dom) :
    realComputableMetricSpace.pt n hn = (Denumerable.ofNat ℚ n : ℝ) := by
  rw [realComputableMetricSpace.pt_def]
  exact congrArg Subtype.val
    (Part.mem_unique (realComputableMetricSpace.numbering.eval_mem hn) (Part.mem_some _))

/-- `realComputableMetricSpace` is effectively separable. -/
theorem isEffectivelySeparable_realComputableMetricSpace :
    realComputableMetricSpace.IsEffectivelySeparable := by
  rw [ComputableMetricSpace.isEffectivelySeparable_iff]
  exact realCMS_dom

/-- The metric Cauchy representation `realComputableMetricSpace.cauchyRep` on `ℝ` is computably
equivalent to `Computability.cauchyRepReal`. -/
theorem cauchyRep_real_computablyEquiv_cauchyRepReal :
    ComputablyEquiv
      (MultiRepresentation.ofRepresentation realComputableMetricSpace.cauchyRep)
      (MultiRepresentation.ofRepresentation cauchyRepReal) := by
  rw [computablyEquiv_ofRepresentation_iff, Representation.computablyEquiv_iff]
  refine ⟨?_, ?_⟩
  · refine isComputableMap_iff.mpr
      ⟨fun p ↦ Part.some fun m ↦ p (m + 1),
        isType2Computable_precomp (Computable.succ.comp Computable.id),
        isRealizer_lift_iff.mpr fun p x hx ↦ ⟨_, Part.mem_some _, ?_⟩⟩
    refine mem_cauchyRepReal_of_abs_sub_le fun m ↦ ?_
    have hdom := realComputableMetricSpace.mem_numbering_dom_of_mem_cauchyRep hx (m + 1)
    have hpt : realComputableMetricSpace.pt (p (m + 1)) hdom =
        (Denumerable.ofNat ℚ (p (m + 1)) : ℝ) := realCMS_pt _ hdom
    have hbound := realComputableMetricSpace.dist_pt_le_of_mem_cauchyRep hx (m + 1) hdom
    rw [hpt, Real.dist_eq, abs_sub_comm] at hbound
    simpa [Nat.cast_add, Nat.cast_one] using hbound
  · refine isComputableMap_iff.mpr
      ⟨fun p ↦ Part.some fun m ↦ p (m + 2),
        isType2Computable_precomp (Computable.succ.comp (Computable.succ.comp Computable.id)),
        isRealizer_lift_iff.mpr fun p x hx ↦ ⟨_, Part.mem_some _, ?_⟩⟩
    rw [ComputableMetricSpace.mem_cauchyRep_iff]
    refine ⟨fun k ↦ realCMS_dom (p (k + 2)), fun i j hij ↦ ?_, ?_⟩
    · have hi := abs_sub_ofNat_le_of_mem_cauchyRepReal hx (i + 2)
      have hj := abs_sub_ofNat_le_of_mem_cauchyRepReal hx (j + 2)
      have hle : (2 : ℝ) ^ (-((i + 2 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-((j + 3 : ℕ) : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hsum : (2 : ℝ) ^ (-((j + 3 : ℕ) : ℤ)) + (2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) <
          (2 : ℝ) ^ (-(j : ℤ)) := by
        have h1 : (2 : ℝ) ^ (-((j + 3 : ℕ) : ℤ)) = (1 / 8 : ℝ) * (2 : ℝ) ^ (-(j : ℤ)) := by
          have hz : (-((j + 3 : ℕ) : ℤ)) = (-(j : ℤ)) + (-3 : ℤ) := by omega
          rw [hz, zpow_add₀ (by norm_num), mul_comm]; norm_num
        have h2 : (2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) = (1 / 4 : ℝ) * (2 : ℝ) ^ (-(j : ℤ)) := by
          have hz : (-((j + 2 : ℕ) : ℤ)) = (-(j : ℤ)) + (-2 : ℤ) := by omega
          rw [hz, zpow_add₀ (by norm_num), mul_comm]; norm_num
        rw [h1, h2]
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(j : ℤ)) := zpow_pos (by positivity) _
        linarith
      have hpt_i : realComputableMetricSpace.pt (p (i + 2)) (realCMS_dom _) =
          (Denumerable.ofNat ℚ (p (i + 2)) : ℝ) := realCMS_pt _ _
      have hpt_j : realComputableMetricSpace.pt (p (j + 2)) (realCMS_dom _) =
          (Denumerable.ofNat ℚ (p (j + 2)) : ℝ) := realCMS_pt _ _
      rw [hpt_i, hpt_j, Real.dist_eq]
      calc
        |(Denumerable.ofNat ℚ (p (i + 2)) : ℝ) - (Denumerable.ofNat ℚ (p (j + 2)) : ℝ)|
            ≤ |(Denumerable.ofNat ℚ (p (i + 2)) : ℝ) - x| +
                |x - (Denumerable.ofNat ℚ (p (j + 2)) : ℝ)| := abs_sub_le _ x _
        _ = |x - (Denumerable.ofNat ℚ (p (i + 2)) : ℝ)| +
              |x - (Denumerable.ofNat ℚ (p (j + 2)) : ℝ)| := by rw [abs_sub_comm]
        _ ≤ (2 : ℝ) ^ (-((i + 2 : ℕ) : ℤ)) + (2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) := add_le_add hi hj
        _ ≤ (2 : ℝ) ^ (-((j + 3 : ℕ) : ℤ)) + (2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) :=
              add_le_add hle le_rfl
        _ < (2 : ℝ) ^ (-(j : ℤ)) := hsum
    · have htend := (mem_cauchyRepReal_iff.mp hx).2
      have htend' : Filter.Tendsto (fun i ↦ (Denumerable.ofNat ℚ (p (i + 2)) : ℝ))
          Filter.atTop (𝓝 x) := (Filter.tendsto_add_atTop_iff_nat 2).mpr htend
      refine htend'.congr fun i ↦ ?_
      exact (realCMS_pt (p (i + 2)) (realCMS_dom _)).symm

private def gammaPFun : ℕ →. Set ℝ := fun n ↦
  ⟨Denumerable.ofNat ℚ n.unpair.1 < Denumerable.ofNat ℚ n.unpair.2,
    fun _ ↦ Set.Ioo (Denumerable.ofNat ℚ n.unpair.1 : ℝ) (Denumerable.ofNat ℚ n.unpair.2 : ℝ)⟩

/-- Subbasis `γ` of open intervals `(a, b) ⊆ ℝ` with rational endpoints `a < b`, coded by pairs
`Nat.pair (encode a) (encode b)`. -/
def gammaSubbasis : NumberedSubbasis ℝ :=
  NumberedSubbasis.ofPFun gammaPFun

theorem gammaSubbasis_def :
    gammaSubbasis = NumberedSubbasis.ofPFun fun n ↦
      ⟨Denumerable.ofNat ℚ n.unpair.1 < Denumerable.ofNat ℚ n.unpair.2,
        fun _ ↦
          Set.Ioo (Denumerable.ofNat ℚ n.unpair.1 : ℝ) (Denumerable.ofNat ℚ n.unpair.2 : ℝ)⟩ := by
  rfl

/-- Domain characterization for `gammaSubbasis`. -/
@[simp, grind =]
theorem mem_dom_gammaSubbasis_iff {n : ℕ} :
    n ∈ gammaSubbasis.dom ↔ Denumerable.ofNat ℚ n.unpair.1 < Denumerable.ofNat ℚ n.unpair.2 := by
  rw [show gammaSubbasis.dom = gammaPFun.Dom from NumberedSubbasis.dom_ofPFun gammaPFun]
  exact Iff.rfl

/-- Paired-code domain characterization for `gammaSubbasis`. -/
theorem pair_mem_dom_gammaSubbasis_iff {n m : ℕ} :
    Nat.pair n m ∈ gammaSubbasis.dom ↔ Denumerable.ofNat ℚ n < Denumerable.ofNat ℚ m := by
  simp only [mem_dom_gammaSubbasis_iff, Nat.unpair_pair]

/-- Evaluation formula for `gammaSubbasis`. -/
@[simp]
theorem setAt_gammaSubbasis (n : ℕ) (hn : n ∈ gammaSubbasis.dom) :
    gammaSubbasis.setAt n hn =
      Set.Ioo (Denumerable.ofNat ℚ n.unpair.1 : ℝ) (Denumerable.ofNat ℚ n.unpair.2 : ℝ) :=
  NumberedSubbasis.setAt_ofPFun gammaPFun n hn

/-- Characterization of sets in `gammaSubbasis.sets` as open intervals with rational endpoints. -/
theorem mem_sets_gammaSubbasis_iff {U : Set ℝ} :
    U ∈ gammaSubbasis.sets ↔ ∃ a b : ℚ, a < b ∧ U = Set.Ioo (a : ℝ) (b : ℝ) := by
  rw [gammaSubbasis.mem_sets_iff_exists_dom]
  refine ⟨fun ⟨n, hn, hUn⟩ ↦ ⟨Denumerable.ofNat ℚ n.unpair.1, Denumerable.ofNat ℚ n.unpair.2,
      mem_dom_gammaSubbasis_iff.mp hn, hUn ▸ setAt_gammaSubbasis n hn⟩,
    fun ⟨a, b, hab, hU⟩ ↦ ?_⟩
  have hdom : Nat.pair (encodeRat a) (encodeRat b) ∈ gammaSubbasis.dom := by
    rw [pair_mem_dom_gammaSubbasis_iff, ofNat_encodeRat, ofNat_encodeRat]
    exact hab
  refine ⟨Nat.pair (encodeRat a) (encodeRat b), hdom, ?_⟩
  rw [setAt_gammaSubbasis, Nat.unpair_pair, ofNat_encodeRat, ofNat_encodeRat, hU]

/-- `gammaSubbasis` covers `ℝ`. -/
theorem coversUniv_gammaSubbasis : gammaSubbasis.CoversUniv := by
  rw [NumberedSubbasis.coversUniv_iff]
  intro x
  obtain ⟨a, hax⟩ := exists_rat_lt x
  obtain ⟨b, hxb⟩ := exists_rat_gt x
  have hab : a < b := Rat.cast_lt.mp (hax.trans hxb)
  have hdom : Nat.pair (encodeRat a) (encodeRat b) ∈ gammaSubbasis.dom := by
    rw [pair_mem_dom_gammaSubbasis_iff, ofNat_encodeRat, ofNat_encodeRat]
    exact hab
  refine ⟨Nat.pair (encodeRat a) (encodeRat b), hdom, ?_⟩
  rw [setAt_gammaSubbasis, Nat.unpair_pair, ofNat_encodeRat, ofNat_encodeRat]
  exact ⟨hax, hxb⟩

private def intervalBoundsAt (w : List ℕ) : ℕ → ℚ × ℚ
  | 0 =>
    let c := w.getD 0 0
    (Denumerable.ofNat ℚ c.unpair.1, Denumerable.ofNat ℚ c.unpair.2)
  | k + 1 =>
    let prev := intervalBoundsAt w k
    let c := w.getD (k + 1) 0
    (max prev.1 (Denumerable.ofNat ℚ c.unpair.1), min prev.2 (Denumerable.ofNat ℚ c.unpair.2))

private theorem computable_neg_int {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Computable f) :
    Computable fun a ↦ -(f a : ℤ) :=
  (primrec_int_neg.to_comp.comp (primrec_int_ofNat.to_comp.comp hf)).of_eq fun a ↦ by
    simp [Int.ofNat_eq_natCast]

private theorem computable_neg_succ_int {α : Type*} [Primcodable α] {f : α → ℕ}
    (hf : Computable f) :
    Computable fun a ↦ -((f a : ℤ) + 1) :=
  (primrec_int_neg.to_comp.comp
    (primrec_int_add.to_comp.comp (primrec_int_ofNat.to_comp.comp hf)
      (Computable.const (1 : ℤ)))).of_eq fun a ↦ by
    simp [Int.ofNat_eq_natCast]

private theorem computable_one_sub_int {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Computable f) :
    Computable fun a ↦ (1 : ℤ) - (f a : ℤ) :=
  (primrec_int_sub.to_comp.comp (Computable.const (1 : ℤ))
    (primrec_int_ofNat.to_comp.comp hf)).of_eq fun a ↦ by
    simp [Int.ofNat_eq_natCast]

private theorem computable_intervalBoundsAt : Computable₂ intervalBoundsAt := by
  let g0 : List ℕ × ℕ → ℚ × ℚ := fun p ↦
    let c := p.1.getD 0 0
    (Denumerable.ofNat ℚ c.unpair.1, Denumerable.ofNat ℚ c.unpair.2)
  have hg0 : Computable g0 := by
    have hc : Computable fun p : List ℕ × ℕ ↦ p.1.getD 0 0 :=
      (Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst (Computable.const 0)
    exact ((Computable.ofNat ℚ).comp (Computable.fst.comp (Computable.unpair.comp hc))).pair
      ((Computable.ofNat ℚ).comp (Computable.snd.comp (Computable.unpair.comp hc)))
  let stepRec : (List ℕ × ℕ) → (ℕ × (ℚ × ℚ)) → ℚ × ℚ := fun p q ↦
    let c := p.1.getD (q.1 + 1) 0
    (max q.2.1 (Denumerable.ofNat ℚ c.unpair.1), min q.2.2 (Denumerable.ofNat ℚ c.unpair.2))
  have hstepRec : Computable₂ stepRec := by
    have hc : Computable fun q : (List ℕ × ℕ) × (ℕ × (ℚ × ℚ)) ↦
        q.1.1.getD (q.2.1 + 1) 0 :=
      (Primrec.list_getD (0 : ℕ)).to_comp.comp (Computable.fst.comp Computable.fst)
        (Computable.succ.comp (Computable.fst.comp Computable.snd))
    have ha : Computable fun q : (List ℕ × ℕ) × (ℕ × (ℚ × ℚ)) ↦
        Denumerable.ofNat ℚ (q.1.1.getD (q.2.1 + 1) 0).unpair.1 :=
      (Computable.ofNat ℚ).comp (Computable.fst.comp (Computable.unpair.comp hc))
    have hb : Computable fun q : (List ℕ × ℕ) × (ℕ × (ℚ × ℚ)) ↦
        Denumerable.ofNat ℚ (q.1.1.getD (q.2.1 + 1) 0).unpair.2 :=
      (Computable.ofNat ℚ).comp (Computable.snd.comp (Computable.unpair.comp hc))
    have hmax := computable_rat_max.comp
      (Computable.fst.comp (Computable.snd.comp Computable.snd)) ha
    have hmin := computable_rat_min.comp
      (Computable.snd.comp (Computable.snd.comp Computable.snd)) hb
    exact (hmax.pair hmin).to₂
  have heq : ∀ (w : List ℕ) (k m : ℕ),
      Nat.rec (g0 (w, m)) (fun y ih ↦ stepRec (w, m) (y, ih)) k = intervalBoundsAt w k := by
    intro w k m
    induction k with
    | zero => rfl
    | succ k ih => dsimp only [intervalBoundsAt, stepRec]; rw [ih]
  exact Computable₂.mk <|
    (Computable.nat_rec (α := List ℕ × ℕ) Computable.snd hg0 hstepRec).of_eq fun ⟨w, k⟩ ↦
      heq w k k

private theorem intervalBoundsAt_congr {u v : List ℕ} (huv : u <+: v) {k : ℕ}
    (hk : k < u.length) :
    intervalBoundsAt v k = intervalBoundsAt u k := by
  induction k with
  | zero =>
    dsimp only [intervalBoundsAt]
    have h0v : 0 < v.length := lt_of_lt_of_le hk huv.length_le
    rw [list_getD_eq_getElem h0v 0, list_getD_eq_getElem hk 0, huv.getElem hk]
  | succ k ih =>
    have hk' : k < u.length := Nat.lt_of_succ_lt hk
    have hkv : k + 1 < v.length := lt_of_lt_of_le hk huv.length_le
    dsimp only [intervalBoundsAt]
    rw [ih hk', list_getD_eq_getElem hkv 0, list_getD_eq_getElem hk 0, huv.getElem hk]

private theorem intervalBoundsAt_mem_and_le (f : ℕ → ℕ) {n k : ℕ} (hk : k < n) :
    ∀ i ≤ k,
      (Denumerable.ofNat ℚ (f i).unpair.1 ≤ (intervalBoundsAt (prefixWord f n) k).1) ∧
      ((intervalBoundsAt (prefixWord f n) k).2 ≤ Denumerable.ofNat ℚ (f i).unpair.2) := by
  induction k with
  | zero =>
    intro i hi
    obtain rfl := Nat.le_zero.mp hi
    dsimp only [intervalBoundsAt]
    rw [getD_prefixWord f hk 0]
    exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    intro i hi
    have hkn : k < n := Nat.lt_of_succ_lt hk
    dsimp only [intervalBoundsAt]
    rw [getD_prefixWord f hk 0]
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hi) with hik | rfl
    · have ih' := ih hkn i (Nat.lt_succ_iff.mp hik)
      exact ⟨ih'.1.trans (le_max_left _ _), (min_le_left _ _).trans ih'.2⟩
    · exact ⟨le_max_right _ _, min_le_right _ _⟩

private theorem intervalBoundsAt_lt_x (f : ℕ → ℕ) {x : ℝ}
    (hx : ∀ i : ℕ, ∃ hi : f i ∈ gammaSubbasis.dom, x ∈ gammaSubbasis.setAt (f i) hi)
    {n k : ℕ} (hk : k < n) :
    ((intervalBoundsAt (prefixWord f n) k).1 : ℝ) < x ∧
      x < ((intervalBoundsAt (prefixWord f n) k).2 : ℝ) := by
  induction k with
  | zero =>
    dsimp only [intervalBoundsAt]
    rw [getD_prefixWord f hk 0]
    obtain ⟨h0, hx0⟩ := hx 0
    rw [setAt_gammaSubbasis _ h0] at hx0
    exact hx0
  | succ k ih =>
    have hkn : k < n := Nat.lt_of_succ_lt hk
    obtain ⟨ihL, ihR⟩ := ih hkn
    obtain ⟨hk1, hxk1⟩ := hx (k + 1)
    rw [setAt_gammaSubbasis _ hk1] at hxk1
    dsimp only [intervalBoundsAt]
    rw [getD_prefixWord f hk 0]
    simp only [Rat.cast_max, Rat.cast_min, max_lt_iff, lt_min_iff]
    exact ⟨⟨ihL, hxk1.1⟩, ⟨ihR, hxk1.2⟩⟩

private theorem rhoMin_gammaSubbasis_computablyTranslates_cauchyRepReal :
    ComputablyTranslates
      (gammaSubbasis.rhoMin coversUniv_gammaSubbasis)
      (MultiRepresentation.ofRepresentation cauchyRepReal) := by
  let P : (List ℕ × ℕ) → ℕ → Bool := fun wm k ↦
    decide ((intervalBoundsAt wm.1 k).2 - (intervalBoundsAt wm.1 k).1 <
      (2 : ℚ) ^ (-((wm.2 : ℤ) + 1)))
  have hP_comp : Computable₂ P := by
    have hsub : Computable fun q : (List ℕ × ℕ) × ℕ ↦
        (intervalBoundsAt q.1.1 q.2).2 - (intervalBoundsAt q.1.1 q.2).1 :=
      (computable_rat_sub.comp
        (Computable.snd.comp (computable_intervalBoundsAt.comp (Computable.fst.comp Computable.fst)
          Computable.snd))
        (Computable.fst.comp (computable_intervalBoundsAt.comp (Computable.fst.comp Computable.fst)
          Computable.snd))).of_eq fun _ ↦ rfl
    have hzpow : Computable fun q : (List ℕ × ℕ) × ℕ ↦ (2 : ℚ) ^ (-((q.1.2 : ℤ) + 1)) :=
      (computable_rat_zpow.comp (Computable.const (2 : ℚ))
        (computable_neg_succ_int (Computable.snd.comp Computable.fst))).of_eq fun _ ↦ rfl
    exact Computable₂.mk <| (computable_decide_rat_lt.comp (hsub.pair hzpow)).of_eq fun _ ↦ rfl
  let step : List ℕ → ℕ → Option ℕ := fun w m ↦
    (firstNat? (P (w, m)) w.length).map fun k ↦ encodeRat (intervalBoundsAt w k).1
  have hcomp_step : Computable₂ step := by
    have hfn : Computable fun wm : List ℕ × ℕ ↦ firstNat? (P wm) wm.1.length :=
      ((computable_firstNat? hP_comp).comp
        (Computable.id.pair (Computable.list_length.comp Computable.fst))).of_eq fun _ ↦ rfl
    have hmap : Computable fun q : (List ℕ × ℕ) × ℕ ↦
        encodeRat (intervalBoundsAt q.1.1 q.2).1 :=
      (Computable.encode.comp (Computable.fst.comp
        (computable_intervalBoundsAt.comp (Computable.fst.comp Computable.fst)
          Computable.snd))).of_eq fun _ ↦ rfl
    exact Computable₂.mk <| (Computable.option_map hfn hmap.to₂).of_eq fun _ ↦ rfl
  have hcons_step : IsPrefixConsistent step := by
    rw [isPrefixConsistent_iff]
    intro u v huv m b hb
    dsimp only [step] at hb ⊢
    obtain ⟨k, hk_fn, rfl⟩ := Option.map_eq_some_iff.mp hb
    have hk_lt : k < u.length := (firstNat?_eq_some_spec hk_fn).1
    have hPQ : ∀ i < u.length, P (v, m) i = P (u, m) i := fun i hi ↦ by
      dsimp only [P]
      rw [intervalBoundsAt_congr huv hi]
    rw [firstNat?_mono huv.length_le hPQ hk_fn, Option.map_some, intervalBoundsAt_congr huv hk_lt]
  refine computablyTranslates_iff_subset.mpr ⟨evalWordMachine (wordMachineOfStep step),
    isType2Computable_iff.mpr ⟨wordMachineOfStep step, computable_wordMachineOfStep hcomp_step,
      hcons_step.isPrefixMonotone_wordMachineOfStep, rfl⟩, fun f hf ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := (gammaSubbasis.rhoMin coversUniv_gammaSubbasis).mem_dom_iff.mp hf
  obtain ⟨hx₀_all, hx₀_sub⟩ := (gammaSubbasis.mem_rhoMin_iff coversUniv_gammaSubbasis).mp hx₀
  have hstep_ex : ∀ m : ℕ, ∃ n : ℕ, ∃ c : ℕ, step (prefixWord f n) m = some c := by
    intro m
    obtain ⟨p, _, hp⟩ :=
      exists_rat_btwn (show x₀ - (2 : ℝ) ^ (-((m : ℤ) + 2)) < x₀ by
        linarith [zpow_pos (by positivity : (0 : ℝ) < 2) (-((m : ℤ) + 2))])
    obtain ⟨q, hxq, hq⟩ :=
      exists_rat_btwn (show x₀ < x₀ + (2 : ℝ) ^ (-((m : ℤ) + 2)) by
        linarith [zpow_pos (by positivity : (0 : ℝ) < 2) (-((m : ℤ) + 2))])
    have hpq : p < q := Rat.cast_lt.mp (hp.trans hxq)
    let U : Set ℝ := Set.Ioo (p : ℝ) (q : ℝ)
    have hU : U ∈ gammaSubbasis.sets := mem_sets_gammaSubbasis_iff.mpr ⟨p, q, hpq, rfl⟩
    obtain ⟨L, hLdom, hLsub⟩ := hx₀_sub U hU ⟨hp, hxq⟩
    let N : ℕ := L.foldr max 0
    have hL_le : ∀ i ∈ L, i ≤ N := fun i hi ↦ by
      clear hLdom hLsub
      dsimp only [N]
      induction L with
      | nil => simp at hi
      | cons a l ih =>
        rcases List.mem_cons.mp hi with rfl | hl
        · exact le_max_left _ _
        · exact le_trans (ih hl) (le_max_right _ _)
    let bnd := intervalBoundsAt (prefixWord f (N + 1)) N
    have hbnd_lt := intervalBoundsAt_lt_x f hx₀_all (Nat.lt_succ_self N)
    have hsub_Ioo : Set.Ioo (bnd.1 : ℝ) (bnd.2 : ℝ) ⊆ U := fun y ⟨hyL, hyR⟩ ↦ by
      refine hLsub (Set.mem_iInter.mpr fun ⟨i, hi⟩ ↦ ?_)
      obtain ⟨hiL, hiR⟩ := intervalBoundsAt_mem_and_le f (Nat.lt_succ_self N) i (hL_le i hi)
      rw [setAt_gammaSubbasis]
      exact ⟨lt_of_le_of_lt (Rat.cast_le.mpr hiL) hyL,
        lt_of_lt_of_le hyR (Rat.cast_le.mpr hiR)⟩
    have hpL : (p : ℝ) ≤ (bnd.1 : ℝ) := by
      by_contra hlt
      push Not at hlt
      let z := ((bnd.1 : ℝ) + min (p : ℝ) (bnd.2 : ℝ)) / 2
      have hz1 : (bnd.1 : ℝ) < z := by
        dsimp only [z]; linarith [lt_min hlt (hbnd_lt.1.trans hbnd_lt.2)]
      have hz2 : z < (bnd.2 : ℝ) := by
        dsimp only [z]
        have hmin : min (p : ℝ) (bnd.2 : ℝ) ≤ (bnd.2 : ℝ) := min_le_right _ _
        linarith [hbnd_lt.1.trans hbnd_lt.2]
      have hzp : z < (p : ℝ) := by
        dsimp only [z]
        have hmin : min (p : ℝ) (bnd.2 : ℝ) ≤ (p : ℝ) := min_le_left _ _
        linarith
      exact absurd (hsub_Ioo ⟨hz1, hz2⟩).1 (not_lt_of_ge hzp.le)
    have hRq : (bnd.2 : ℝ) ≤ (q : ℝ) := by
      by_contra hlt
      push Not at hlt
      let z := (max (q : ℝ) (bnd.1 : ℝ) + (bnd.2 : ℝ)) / 2
      have hz1 : (bnd.1 : ℝ) < z := by
        dsimp only [z]
        have hmax : (bnd.1 : ℝ) ≤ max (q : ℝ) (bnd.1 : ℝ) := le_max_right _ _
        linarith [hbnd_lt.1.trans hbnd_lt.2]
      have hz2 : z < (bnd.2 : ℝ) := by
        dsimp only [z]; linarith [max_lt hlt (hbnd_lt.1.trans hbnd_lt.2)]
      have hzq : (q : ℝ) < z := by
        dsimp only [z]
        have hmax : (q : ℝ) ≤ max (q : ℝ) (bnd.1 : ℝ) := le_max_left _ _
        linarith
      exact absurd (hsub_Ioo ⟨hz1, hz2⟩).2 (not_lt_of_ge hzq.le)
    have hwidth_real : ((bnd.2 - bnd.1 : ℚ) : ℝ) < (2 : ℝ) ^ (-((m : ℤ) + 1)) := by
      have h2 : (2 : ℝ) ^ (-((m : ℤ) + 2)) + (2 : ℝ) ^ (-((m : ℤ) + 2)) =
          (2 : ℝ) ^ (-((m : ℤ) + 1)) := by
        have hz : (-((m : ℤ) + 1)) = (-((m : ℤ) + 2)) + 1 := by omega
        rw [hz, zpow_add₀ (by norm_num), zpow_one, mul_two]
      rw [Rat.cast_sub]
      linarith
    have hwidth : bnd.2 - bnd.1 < (2 : ℚ) ^ (-((m : ℤ) + 1)) := by
      rw [← Rat.cast_lt (K := ℝ)]
      rwa [Rat.cast_zpow, Rat.cast_ofNat]
    have hPN : P (prefixWord f (N + 1), m) N = true := by
      simp only [P, decide_eq_true_eq]
      exact hwidth
    obtain ⟨k, _, hk_fn, _⟩ :=
      exists_firstNat?_of_pos (n := (prefixWord f (N + 1)).length)
        (by rw [length_prefixWord]; exact Nat.lt_succ_self N) hPN
    refine ⟨N + 1, encodeRat (intervalBoundsAt (prefixWord f (N + 1)) k).1, ?_⟩
    dsimp only [step]
    rw [hk_fn, Option.map_some]
  let g : ℕ → ℕ := fun m ↦ (hstep_ex m).choose_spec.choose
  have hg_step : ∀ m : ℕ, ∃ n : ℕ, step (prefixWord f n) m = some (g m) :=
    fun m ↦ ⟨(hstep_ex m).choose, (hstep_ex m).choose_spec.choose_spec⟩
  have hg_mem : g ∈ evalWordMachine (wordMachineOfStep step) f :=
    hcons_step.mem_evalWordMachine_wordMachineOfStep_iff.mpr hg_step
  refine ⟨g, hg_mem, fun x hx ↦ ?_⟩
  rw [MultiRepresentation.mem_ofRepresentation_iff]
  refine mem_cauchyRepReal_of_abs_sub_le fun m ↦ ?_
  obtain ⟨n, hn⟩ := hg_step m
  dsimp only [step] at hn
  obtain ⟨k, hk_fn, hgk⟩ := Option.map_eq_some_iff.mp hn
  obtain ⟨hkn, hPk⟩ := firstNat?_eq_some_spec hk_fn
  rw [length_prefixWord] at hkn
  have hx_all := ((gammaSubbasis.mem_rhoMin_iff coversUniv_gammaSubbasis).mp hx).1
  have hlt := intervalBoundsAt_lt_x f hx_all hkn
  have hwidth : ((intervalBoundsAt (prefixWord f n) k).2 : ℝ) -
      ((intervalBoundsAt (prefixWord f n) k).1 : ℝ) < (2 : ℝ) ^ (-((m : ℤ) + 1)) := by
    simp only [P, decide_eq_true_eq] at hPk
    have h := Rat.cast_lt (K := ℝ).mpr hPk
    rwa [Rat.cast_sub, Rat.cast_zpow, Rat.cast_ofNat] at h
  rw [← hgk, ofNat_encodeRat, abs_of_pos (sub_pos.mpr hlt.1)]
  linarith

private theorem cauchyRepReal_computablyTranslates_rhoMin_gammaSubbasis :
    ComputablyTranslates
      (MultiRepresentation.ofRepresentation cauchyRepReal)
      (gammaSubbasis.rhoMin coversUniv_gammaSubbasis) := by
  let F : (ℕ → ℕ) → (ℕ → ℕ) := fun p k ↦
    let q := Denumerable.ofNat ℚ (p k)
    let rad := (2 : ℚ) ^ (1 - (k : ℤ))
    Nat.pair (encodeRat (q - rad)) (encodeRat (q + rad))
  let out : List ℕ → ℕ → ℕ := fun w k ↦
    let q := Denumerable.ofNat ℚ (w.getD k 0)
    let rad := (2 : ℚ) ^ (1 - (k : ℤ))
    Nat.pair (encodeRat (q - rad)) (encodeRat (q + rad))
  have hout_comp : Computable₂ out := by
    have hq : Computable fun p : List ℕ × ℕ ↦ Denumerable.ofNat ℚ (p.1.getD p.2 0) :=
      ((Computable.ofNat ℚ).comp
        ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst Computable.snd)).of_eq
        fun _ ↦ rfl
    have hrad : Computable fun p : List ℕ × ℕ ↦ (2 : ℚ) ^ (1 - (p.2 : ℤ)) :=
      (computable_rat_zpow.comp (Computable.const (2 : ℚ))
        (computable_one_sub_int Computable.snd)).of_eq fun _ ↦ rfl
    exact Computable₂.mk <| (Primrec₂.natPair.to_comp.comp
      (Computable.encode.comp (computable_rat_sub.comp hq hrad))
      (Computable.encode.comp (computable_rat_add.comp hq hrad))).of_eq fun _ ↦ rfl
  have hF : IsType2Computable (fun p : ℕ → ℕ ↦ Part.some (F p)) :=
    IsType2Computable.of_req_out (Computable.succ.comp Computable.snd).to₂ hout_comp
      (fun _ _ _ _ _ ↦ rfl)
      (fun u v k huv hlen ↦ by
        dsimp only [out]
        have hku : k < u.length := by omega
        have hkv : k < v.length := lt_of_lt_of_le hku huv.length_le
        rw [list_getD_eq_getElem hkv 0, list_getD_eq_getElem hku 0, huv.getElem hku])
      (fun p k ↦ ⟨k + 1, le_rfl, by dsimp only [out, F]; rw [getD_prefixWord p (by omega) 0]⟩)
  refine computablyTranslates_iff_subset.mpr
    ⟨_, hF, fun p _ ↦ ⟨F p, Part.mem_some _, fun x hx ↦ ?_⟩⟩
  rw [MultiRepresentation.mem_ofRepresentation_iff] at hx
  rw [gammaSubbasis.mem_rhoMin_iff coversUniv_gammaSubbasis]
  have hrad_pos : ∀ k : ℕ, (0 : ℚ) < (2 : ℚ) ^ (1 - (k : ℤ)) :=
    fun k ↦ zpow_pos (by positivity) _
  have hdom_all : ∀ k : ℕ, F p k ∈ gammaSubbasis.dom := fun k ↦ by
    dsimp only [F]
    rw [pair_mem_dom_gammaSubbasis_iff, ofNat_encodeRat, ofNat_encodeRat]
    linarith [hrad_pos k]
  refine ⟨fun k ↦ ⟨hdom_all k, ?_⟩, fun U hU hxU ↦ ?_⟩
  · rw [setAt_gammaSubbasis]
    dsimp only [F]
    rw [Nat.unpair_pair, ofNat_encodeRat, ofNat_encodeRat]
    have hxerr := abs_sub_ofNat_le_of_mem_cauchyRepReal hx k
    have hpow : (2 : ℝ) ^ (-(k : ℤ)) < (((2 : ℚ) ^ (1 - (k : ℤ)) : ℚ) : ℝ) := by
      have h1 : (((2 : ℚ) ^ (1 - (k : ℤ)) : ℚ) : ℝ) = (2 : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) := by
        have hz : (1 - (k : ℤ)) = 1 + (-(k : ℤ)) := by omega
        rw [Rat.cast_zpow, Rat.cast_ofNat, hz, zpow_add₀ (by norm_num), zpow_one]
      rw [h1]
      linarith [zpow_pos (by positivity : (0 : ℝ) < 2) (-(k : ℤ))]
    rw [abs_sub_le_iff] at hxerr
    rw [Rat.cast_sub, Rat.cast_add]
    exact ⟨by linarith [hxerr.2], by linarith [hxerr.1]⟩
  · obtain ⟨a, b, _, rfl⟩ := mem_sets_gammaSubbasis_iff.mp hU
    have hδ : 0 < min (x - (a : ℝ)) ((b : ℝ) - x) :=
      lt_min (sub_pos.mpr hxU.1) (sub_pos.mpr hxU.2)
    obtain ⟨k, hk⟩ := exists_two_pow_neg_lt (ε := min (x - (a : ℝ)) ((b : ℝ) - x) / 3) (by linarith)
    refine ⟨[k], fun i hi ↦ List.mem_singleton.mp hi ▸ hdom_all k, fun y hy ↦ ?_⟩
    have hyk := Set.mem_iInter.mp hy ⟨k, List.mem_singleton_self k⟩
    rw [setAt_gammaSubbasis] at hyk
    dsimp only [F] at hyk
    simp only [Nat.unpair_pair, ofNat_encodeRat, Rat.cast_sub, Rat.cast_add, Set.mem_Ioo] at hyk
    have hxerr := abs_sub_ofNat_le_of_mem_cauchyRepReal hx k
    have hpow : (((2 : ℚ) ^ (1 - (k : ℤ)) : ℚ) : ℝ) = (2 : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) := by
      have hz : (1 - (k : ℤ)) = 1 + (-(k : ℤ)) := by omega
      rw [Rat.cast_zpow, Rat.cast_ofNat, hz, zpow_add₀ (by norm_num), zpow_one]
    rw [hpow] at hyk
    rw [abs_sub_le_iff] at hxerr
    have hmin1 : min (x - (a : ℝ)) ((b : ℝ) - x) ≤ x - (a : ℝ) := min_le_left _ _
    have hmin2 : min (x - (a : ℝ)) ((b : ℝ) - x) ≤ (b : ℝ) - x := min_le_right _ _
    exact ⟨by linarith [hyk.1, hxerr.1], by linarith [hyk.2, hxerr.2]⟩

/-- `gammaSubbasis.rhoMin` is computably equivalent to `Computability.cauchyRepReal` (`ℝ`). -/
theorem rhoMin_gammaSubbasis_computablyEquiv_cauchyRepReal :
    ComputablyEquiv
      (gammaSubbasis.rhoMin coversUniv_gammaSubbasis)
      (MultiRepresentation.ofRepresentation cauchyRepReal) :=
  computablyEquiv_iff.mpr
    ⟨rhoMin_gammaSubbasis_computablyTranslates_cauchyRepReal,
      cauchyRepReal_computablyTranslates_rhoMin_gammaSubbasis⟩

/-! ## Section 5: Positive equivalences and reductions on computable metric spaces -/

namespace ComputableMetricSpace

variable {X : Type*} [MetricSpace X]

/-- Forward direction of Proposition 5.7 (and Proposition 5.2): `M.cauchyRep` computably
translates to `M.ballNumbering.rhoStrong M.strongLt`. -/
theorem cauchyRep_computablyTranslates_rhoStrong (M : ComputableMetricSpace X) :
    ComputablyTranslates
      (MultiRepresentation.ofRepresentation M.cauchyRep)
      (M.ballNumbering.rhoStrong M.strongLt M.coversUniv_ballNumbering
        M.hasStrongNhdsBases_strongLt) := by
  let F : (ℕ → ℕ) → (ℕ → ℕ) := fun p n ↦
    Nat.pair (p (n + 1)) (encodeRat ((2 : ℚ) ^ (-(n : ℤ))))
  let req : List ℕ → ℕ → ℕ := fun _ n ↦ n + 2
  let out : List ℕ → ℕ → ℕ := fun w n ↦
    Nat.pair (w.getD (n + 1) 0) (encodeRat ((2 : ℚ) ^ (-(n : ℤ))))
  have hout_comp : Computable₂ out := by
    have hr : Computable fun p : List ℕ × ℕ ↦ encodeRat ((2 : ℚ) ^ (-(p.2 : ℤ))) :=
      (Computable.encode.comp (computable_rat_zpow.comp (Computable.const (2 : ℚ))
        (computable_neg_int Computable.snd))).of_eq fun _ ↦ rfl
    exact Computable₂.mk <| (Primrec₂.natPair.to_comp.comp
      ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst
        (Computable.succ.comp Computable.snd)) hr).of_eq fun _ ↦ rfl
  have hreq_comp : Computable₂ req :=
    Computable₂.mk <| (Computable.succ.comp (Computable.succ.comp Computable.snd)).of_eq
      fun _ ↦ rfl
  have hF : IsType2Computable (fun p : ℕ → ℕ ↦ Part.some (F p)) :=
    IsType2Computable.of_req_out hreq_comp hout_comp (fun _ _ _ _ _ ↦ rfl)
      (fun u v n huv hlen ↦ by
        dsimp only [out, req] at hlen ⊢
        have hnu : n + 1 < u.length := by omega
        have hnv : n + 1 < v.length := lt_of_lt_of_le hnu huv.length_le
        rw [list_getD_eq_getElem hnv 0, list_getD_eq_getElem hnu 0, huv.getElem hnu])
      (fun p n ↦ ⟨n + 2, le_rfl, by
        dsimp only [out, F]
        rw [getD_prefixWord p (by omega) 0]⟩)
  refine computablyTranslates_iff_subset.mpr
    ⟨_, hF, fun p _ ↦ ⟨F p, Part.mem_some _, fun x hx ↦ ?_⟩⟩
  rw [MultiRepresentation.mem_ofRepresentation_iff] at hx
  rw [NumberedSubbasis.mem_rhoStrong_iff, NumberedSubbasis.isStrongNhdsBasis_iff]
  have hdom_all : ∀ n : ℕ, F p n ∈ M.ballNumbering.dom := fun n ↦ by
    dsimp only [F]
    rw [M.pair_mem_dom_ballNumbering_iff, ofNat_encodeRat]
    exact ⟨M.mem_numbering_dom_of_mem_cauchyRep hx (n + 1), zpow_pos (by positivity) _⟩
  refine ⟨⟨fun _ ⟨n, hn⟩ ↦ hn ▸ hdom_all n, fun b hb ↦ ?_⟩, fun b₁ hb₁ hxb₁ ↦ ?_⟩
  · rcases hb with ⟨n, rfl⟩
    rw [M.setAt_ballNumbering, Metric.mem_ball, M.center_def (F p n), M.radius_def (F p n)]
    have hpt : M.pt (F p n).unpair.1 (M.mem_dom_ballNumbering_iff.mp (hdom_all n)).1 =
        M.pt (p (n + 1)) (M.mem_numbering_dom_of_mem_cauchyRep hx (n + 1)) :=
      pt_eq_of_eq M (congrArg Prod.fst (Nat.unpair_pair _ _)) _ _
    have hrad : (Denumerable.ofNat ℚ (F p n).unpair.2 : ℝ) = (2 : ℝ) ^ (-(n : ℤ)) := by
      dsimp only [F]
      rw [Nat.unpair_pair, ofNat_encodeRat, Rat.cast_zpow, Rat.cast_ofNat]
    rw [dist_comm, hpt, hrad]
    have hle := M.dist_pt_le_of_mem_cauchyRep hx (n + 1)
      (M.mem_numbering_dom_of_mem_cauchyRep hx (n + 1))
    have hlt : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) < (2 : ℝ) ^ (-(n : ℤ)) :=
      zpow_lt_zpow_right₀ (by norm_num) (by omega)
    exact hle.trans_lt hlt
  · rw [M.setAt_ballNumbering, Metric.mem_ball] at hxb₁
    have hδ : 0 < (M.radius b₁ hb₁ : ℝ) - dist x (M.center b₁ hb₁) := sub_pos.mpr hxb₁
    obtain ⟨n, hn⟩ := exists_two_pow_neg_lt (ε := ((M.radius b₁ hb₁ : ℝ) -
      dist x (M.center b₁ hb₁)) / 2) (by linarith)
    refine ⟨F p n, Set.mem_range_self n, ?_⟩
    rw [M.strongLt_iff_of_dom (hdom_all n) hb₁, M.center_def (F p n), M.radius_def (F p n)]
    have hpt : M.pt (F p n).unpair.1 (M.mem_dom_ballNumbering_iff.mp (hdom_all n)).1 =
        M.pt (p (n + 1)) (M.mem_numbering_dom_of_mem_cauchyRep hx (n + 1)) :=
      pt_eq_of_eq M (congrArg Prod.fst (Nat.unpair_pair _ _)) _ _
    have hrad : (Denumerable.ofNat ℚ (F p n).unpair.2 : ℝ) = (2 : ℝ) ^ (-(n : ℤ)) := by
      dsimp only [F]
      rw [Nat.unpair_pair, ofNat_encodeRat, Rat.cast_zpow, Rat.cast_ofNat]
    rw [hpt, hrad]
    have hle := M.dist_pt_le_of_mem_cauchyRep hx (n + 1)
      (M.mem_numbering_dom_of_mem_cauchyRep hx (n + 1))
    have hlt : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) < (2 : ℝ) ^ (-(n : ℤ)) :=
      zpow_lt_zpow_right₀ (by norm_num) (by omega)
    have htri := dist_triangle
      (M.pt (p (n + 1)) (M.mem_numbering_dom_of_mem_cauchyRep hx (n + 1))) x (M.center b₁ hb₁)
    linarith

/-- Backward direction of Proposition 5.7: `M.ballNumbering.rhoStrong M.strongLt` computably
translates to `M.cauchyRep` by searching for balls of radius `< 2 ^ (-(n + 1))`. -/
theorem rhoStrong_strongLt_computablyTranslates_cauchyRep (M : ComputableMetricSpace X) :
    ComputablyTranslates
      (M.ballNumbering.rhoStrong M.strongLt M.coversUniv_ballNumbering
        M.hasStrongNhdsBases_strongLt)
      (MultiRepresentation.ofRepresentation M.cauchyRep) := by
  let P : (List ℕ × ℕ) → ℕ → Bool := fun wn k ↦
    decide (Denumerable.ofNat ℚ (wn.1.getD k 0).unpair.2 < (2 : ℚ) ^ (-((wn.2 : ℤ) + 1)))
  have hP_comp : Computable₂ P := by
    have hrad : Computable fun q : (List ℕ × ℕ) × ℕ ↦
        Denumerable.ofNat ℚ (q.1.1.getD q.2 0).unpair.2 :=
      ((Computable.ofNat ℚ).comp
        (Computable.snd.comp (Computable.unpair.comp
          ((Primrec.list_getD (0 : ℕ)).to_comp.comp
            (Computable.fst.comp Computable.fst) Computable.snd)))).of_eq fun _ ↦ rfl
    have hzpow : Computable fun q : (List ℕ × ℕ) × ℕ ↦ (2 : ℚ) ^ (-((q.1.2 : ℤ) + 1)) :=
      (computable_rat_zpow.comp (Computable.const (2 : ℚ))
        (computable_neg_succ_int (Computable.snd.comp Computable.fst))).of_eq fun _ ↦ rfl
    exact Computable₂.mk <| (computable_decide_rat_lt.comp (hrad.pair hzpow)).of_eq fun _ ↦ rfl
  let step : List ℕ → ℕ → Option ℕ := fun w n ↦
    (firstNat? (P (w, n)) w.length).map fun k ↦ (w.getD k 0).unpair.1
  have hcomp_step : Computable₂ step := by
    have hfn : Computable fun wn : List ℕ × ℕ ↦ firstNat? (P wn) wn.1.length :=
      ((computable_firstNat? hP_comp).comp
        (Computable.id.pair (Computable.list_length.comp Computable.fst))).of_eq fun _ ↦ rfl
    have hcen : Computable fun q : (List ℕ × ℕ) × ℕ ↦ (q.1.1.getD q.2 0).unpair.1 :=
      (Computable.fst.comp (Computable.unpair.comp
        ((Primrec.list_getD (0 : ℕ)).to_comp.comp
          (Computable.fst.comp Computable.fst) Computable.snd))).of_eq fun _ ↦ rfl
    exact Computable₂.mk <| (Computable.option_map hfn hcen.to₂).of_eq fun _ ↦ rfl
  have hcons_step : IsPrefixConsistent step := by
    rw [isPrefixConsistent_iff]
    intro u v huv n b hb
    dsimp only [step] at hb ⊢
    obtain ⟨k, hk_fn, rfl⟩ := Option.map_eq_some_iff.mp hb
    have hk_lt : k < u.length := (firstNat?_eq_some_spec hk_fn).1
    have hk_v : k < v.length := lt_of_lt_of_le hk_lt huv.length_le
    have hPQ : ∀ i < u.length, P (v, n) i = P (u, n) i := fun i hi ↦ by
      have hiv : i < v.length := lt_of_lt_of_le hi huv.length_le
      dsimp only [P]
      rw [list_getD_eq_getElem hiv 0, list_getD_eq_getElem hi 0, huv.getElem hi]
    rw [firstNat?_mono huv.length_le hPQ hk_fn, Option.map_some,
      list_getD_eq_getElem hk_v 0, list_getD_eq_getElem hk_lt 0, huv.getElem hk_lt]
  refine computablyTranslates_iff_subset.mpr ⟨evalWordMachine (wordMachineOfStep step),
    isType2Computable_iff.mpr ⟨wordMachineOfStep step, computable_wordMachineOfStep hcomp_step,
      hcons_step.isPrefixMonotone_wordMachineOfStep, rfl⟩, fun q hq ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := (M.ballNumbering.rhoStrong M.strongLt M.coversUniv_ballNumbering
    M.hasStrongNhdsBases_strongLt).mem_dom_iff.mp hq
  rw [NumberedSubbasis.mem_rhoStrong_iff, NumberedSubbasis.isStrongNhdsBasis_iff] at hx₀
  have hstep_ex : ∀ n : ℕ, ∃ m : ℕ, ∃ b : ℕ, step (prefixWord q m) n = some b := by
    intro n
    obtain ⟨y, hy_dense, hxy⟩ := Metric.mem_closure_iff.mp (M.dense x₀)
      ((2 : ℝ) ^ (-((n : ℤ) + 2))) (zpow_pos (by positivity) _)
    obtain ⟨c, hc, hcy⟩ := M.numbering.exists_eval_eq ⟨y, hy_dense⟩
    have hpt : M.pt c hc = y := by
      rw [M.pt_def]
      exact congrArg Subtype.val hcy
    let b₁ := Nat.pair c (encodeRat ((2 : ℚ) ^ (-((n : ℤ) + 1))))
    have hb₁ : b₁ ∈ M.ballNumbering.dom := by
      rw [M.pair_mem_dom_ballNumbering_iff, ofNat_encodeRat]
      exact ⟨hc, zpow_pos (by positivity) _⟩
    have hxb₁ : x₀ ∈ M.ballNumbering.setAt b₁ hb₁ := by
      rw [M.setAt_ballNumbering_pair hb₁, hpt, ofNat_encodeRat, Metric.mem_ball]
      have hlt : (2 : ℝ) ^ (-((n : ℤ) + 2)) < (2 : ℝ) ^ (-((n : ℤ) + 1)) :=
        zpow_lt_zpow_right₀ (by norm_num) (by omega)
      have hcast : (((2 : ℚ) ^ (-((n : ℤ) + 1)) : ℚ) : ℝ) = (2 : ℝ) ^ (-((n : ℤ) + 1)) := by
        rw [Rat.cast_zpow, Rat.cast_ofNat]
      rw [hcast]
      exact hxy.trans hlt
    obtain ⟨_, ⟨k₀, rfl⟩, hstr⟩ := hx₀.2 b₁ hb₁ hxb₁
    obtain ⟨hk₀, _, hlt⟩ := M.strongLt_iff.mp hstr
    rw [M.radius_pair hb₁, ofNat_encodeRat, M.radius_def] at hlt
    have hrad_lt : Denumerable.ofNat ℚ (q k₀).unpair.2 < (2 : ℚ) ^ (-((n : ℤ) + 1)) := by
      rw [← Rat.cast_lt (K := ℝ)]
      have hdist : 0 ≤ dist (M.center (q k₀) hk₀) (M.center b₁ hb₁) := dist_nonneg
      have hcast : (((2 : ℚ) ^ (-((n : ℤ) + 1)) : ℚ) : ℝ) = (2 : ℝ) ^ (-((n : ℤ) + 1)) := by
        rw [Rat.cast_zpow, Rat.cast_ofNat]
      rw [hcast]
      linarith
    have hPk₀ : P (prefixWord q (k₀ + 1), n) k₀ = true := by
      simp only [P, decide_eq_true_eq]
      rw [getD_prefixWord q (Nat.lt_succ_self k₀) 0]
      exact hrad_lt
    obtain ⟨k, hk_lt, hk_fn, _⟩ :=
      exists_firstNat?_of_pos (n := (prefixWord q (k₀ + 1)).length)
        (by rw [length_prefixWord]; exact Nat.lt_succ_self k₀) hPk₀
    refine ⟨k₀ + 1, ((prefixWord q (k₀ + 1)).getD k 0).unpair.1, ?_⟩
    dsimp only [step]
    rw [hk_fn, Option.map_some]
  let p : ℕ → ℕ := fun n ↦ (hstep_ex n).choose_spec.choose
  have hp_step : ∀ n : ℕ, ∃ m : ℕ, step (prefixWord q m) n = some (p n) :=
    fun n ↦ ⟨(hstep_ex n).choose, (hstep_ex n).choose_spec.choose_spec⟩
  have hp_mem : p ∈ evalWordMachine (wordMachineOfStep step) q :=
    hcons_step.mem_evalWordMachine_wordMachineOfStep_iff.mpr hp_step
  have hp_idx : ∀ n : ℕ, ∃ k : ℕ,
      p n = (q k).unpair.1 ∧ Denumerable.ofNat ℚ (q k).unpair.2 < (2 : ℚ) ^ (-((n : ℤ) + 1)) := by
    intro n
    obtain ⟨m, hm⟩ := hp_step n
    dsimp only [step] at hm
    obtain ⟨k, hk_fn, hpk⟩ := Option.map_eq_some_iff.mp hm
    obtain ⟨hkm, hPk⟩ := firstNat?_eq_some_spec hk_fn
    rw [length_prefixWord] at hkm
    rw [getD_prefixWord q hkm 0] at hpk
    simp only [P, decide_eq_true_eq] at hPk
    rw [getD_prefixWord q hkm 0] at hPk
    exact ⟨k, hpk.symm, hPk⟩
  refine ⟨p, hp_mem, fun x hx ↦ ?_⟩
  rw [NumberedSubbasis.mem_rhoStrong_iff, NumberedSubbasis.isStrongNhdsBasis_iff] at hx
  rw [MultiRepresentation.mem_ofRepresentation_iff, M.mem_cauchyRep_iff]
  have hdom_q : ∀ k : ℕ, q k ∈ M.ballNumbering.dom :=
    fun k ↦ hx.1.1 (Set.mem_range_self k)
  have hdom_p : ∀ n : ℕ, p n ∈ M.numbering.dom := fun n ↦ by
    obtain ⟨k, hpk, _⟩ := hp_idx n
    rw [hpk]
    exact (M.mem_dom_ballNumbering_iff.mp (hdom_q k)).1
  have hdist_p : ∀ n : ℕ,
      dist (M.pt (p n) (hdom_p n)) x < (2 : ℝ) ^ (-((n : ℤ) + 1)) := fun n ↦ by
    obtain ⟨k, hpk, hrad⟩ := hp_idx n
    have hxk := hx.1.2 (q k) (Set.mem_range_self k)
    rw [M.setAt_ballNumbering, Metric.mem_ball, M.center_def, M.radius_def] at hxk
    have hpt_eq : M.pt (p n) (hdom_p n) = M.pt (q k).unpair.1 (M.mem_dom_ballNumbering_iff.mp
        (hdom_q k)).1 :=
      pt_eq_of_eq M hpk _ _
    rw [hpt_eq, dist_comm]
    have hrad_real : (Denumerable.ofNat ℚ (q k).unpair.2 : ℝ) < (2 : ℝ) ^ (-((n : ℤ) + 1)) := by
      have h := Rat.cast_lt (K := ℝ).mpr hrad
      rwa [Rat.cast_zpow, Rat.cast_ofNat] at h
    exact hxk.trans hrad_real
  refine ⟨hdom_p, fun i j hij ↦ ?_, ?_⟩
  · have hle : (2 : ℝ) ^ (-((i : ℤ) + 1)) ≤ (2 : ℝ) ^ (-((j : ℤ) + 1)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hsum : (2 : ℝ) ^ (-((j : ℤ) + 1)) + (2 : ℝ) ^ (-((j : ℤ) + 1)) = (2 : ℝ) ^ (-(j : ℤ)) :=
      by
        have hz : (-(j : ℤ)) = (-((j : ℤ) + 1)) + 1 := by omega
        rw [hz, zpow_add₀ (by norm_num), zpow_one, mul_two]
    calc
      dist (M.pt (p i) (hdom_p i)) (M.pt (p j) (hdom_p j))
          ≤ dist (M.pt (p i) (hdom_p i)) x + dist x (M.pt (p j) (hdom_p j)) := dist_triangle _ x _
      _ = dist (M.pt (p i) (hdom_p i)) x + dist (M.pt (p j) (hdom_p j)) x := by rw [dist_comm x]
      _ < (2 : ℝ) ^ (-((i : ℤ) + 1)) + (2 : ℝ) ^ (-((j : ℤ) + 1)) :=
            add_lt_add (hdist_p i) (hdist_p j)
      _ ≤ (2 : ℝ) ^ (-((j : ℤ) + 1)) + (2 : ℝ) ^ (-((j : ℤ) + 1)) := add_le_add hle le_rfl
      _ = (2 : ℝ) ^ (-(j : ℤ)) := hsum
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_two_pow_neg_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hle : (2 : ℝ) ^ (-((n : ℤ) + 1)) ≤ (2 : ℝ) ^ (-(N : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact (hdist_p n).trans (hle.trans_lt hN)

/-- **Proposition 5.7 (`rhoStrong` with `strongLt`)**: On any computable metric space `M`,
`M.cauchyRep` and `M.ballNumbering.rhoStrong M.strongLt` are computably equivalent. -/
theorem cauchyRep_computablyEquiv_rhoStrong (M : ComputableMetricSpace X) :
    ComputablyEquiv
      (MultiRepresentation.ofRepresentation M.cauchyRep)
      (M.ballNumbering.rhoStrong M.strongLt M.coversUniv_ballNumbering
        M.hasStrongNhdsBases_strongLt) :=
  computablyEquiv_iff.mpr
    ⟨M.cauchyRep_computablyTranslates_rhoStrong,
      M.rhoStrong_strongLt_computablyTranslates_cauchyRep⟩

/-- **Proposition 5.7 (`rhoStrong` with `strongLe`)**: On any computable metric space `M`,
`M.cauchyRep` and `M.ballNumbering.rhoStrong M.strongLe` are computably equivalent. -/
theorem cauchyRep_computablyEquiv_rhoStrong_strongLe (M : ComputableMetricSpace X) :
    ComputablyEquiv
      (MultiRepresentation.ofRepresentation M.cauchyRep)
      (M.ballNumbering.rhoStrong M.strongLe M.coversUniv_ballNumbering
        M.hasStrongNhdsBases_strongLe) :=
  M.cauchyRep_computablyEquiv_rhoStrong.trans
    M.rhoStrong_strongLt_computablyEquiv_rhoStrong_strongLe

/-- **Proposition 5.7 (`rhoSubStrong`)**: On any computable metric space `M`, `M.cauchyRep` and
`M.ballNumbering.rhoSubStrong (M.ballNumbering.inducedStrongInclusion M.strongLt)` are computably
equivalent. -/
theorem cauchyRep_computablyEquiv_rhoSubStrong (M : ComputableMetricSpace X) :
    ComputablyEquiv
      (MultiRepresentation.ofRepresentation M.cauchyRep)
      (M.ballNumbering.rhoSubStrong
        (M.ballNumbering.inducedStrongInclusion M.strongLt)
        M.hasStrongNhdsBases_strongLt.inducedStrongInclusion) :=
  M.cauchyRep_computablyEquiv_rhoStrong.trans M.rhoStrong_strongLt_computablyEquiv_rhoSubStrong

/-- **Proposition 5.2**: On any computable metric space `M`, `M.cauchyRep` computably translates to
`M.ballNumbering.rhoMin`. -/
theorem cauchyRep_computablyTranslates_rhoMin (M : ComputableMetricSpace X) :
    ComputablyTranslates
      (MultiRepresentation.ofRepresentation M.cauchyRep)
      (M.ballNumbering.rhoMin M.coversUniv_ballNumbering) :=
  (computablyEquiv_iff.mp M.cauchyRep_computablyEquiv_rhoStrong).1.trans
    (M.ballNumbering.rhoStrong_computablyTranslates_rhoMin M.isStrongInclusion_strongLt
      M.coversUniv_ballNumbering M.hasStrongNhdsBases_strongLt)

/-- **Proposition 5.4**: On any computable metric space `M`, `M.ballNumbering.rhoMax` computably
translates to `M.cauchyRep`. -/
theorem rhoMax_computablyTranslates_cauchyRep (M : ComputableMetricSpace X) :
    ComputablyTranslates
      (M.ballNumbering.rhoMax M.coversUniv_ballNumbering)
      (MultiRepresentation.ofRepresentation M.cauchyRep) :=
  (M.ballNumbering.rhoMax_computablyTranslates_rhoStrong M.strongLt
    M.coversUniv_ballNumbering M.hasStrongNhdsBases_strongLt).trans
    (computablyEquiv_iff.mp M.cauchyRep_computablyEquiv_rhoStrong).2

/-- **Proposition 5.5**: On any effectively separable computable metric space `M`,
`M.cauchyRep` and `M.ballNumbering.rhoMax` are computably equivalent. -/
theorem IsEffectivelySeparable.cauchyRep_computablyEquiv_rhoMax
    {M : ComputableMetricSpace X} (htot : M.IsEffectivelySeparable) :
    ComputablyEquiv
      (MultiRepresentation.ofRepresentation M.cauchyRep)
      (M.ballNumbering.rhoMax M.coversUniv_ballNumbering) := by
  refine computablyEquiv_iff.mpr ⟨?_, M.rhoMax_computablyTranslates_cauchyRep⟩
  have htot' : ∀ n : ℕ, n ∈ M.numbering.dom := M.isEffectivelySeparable_iff.mp htot
  obtain ⟨μ, hμ_comp, hμ_approx⟩ := M.exists_total_ratApprox_dist htot
  let req : List ℕ → ℕ → ℕ := fun _ idx ↦ max idx.unpair.2 2 + 1
  let out : List ℕ → ℕ → ℕ := fun w idx ↦
    let n := idx.unpair.1.unpair.1
    let m := idx.unpair.1.unpair.2
    let k := idx.unpair.2
    let r := Denumerable.ofNat ℚ m
    let pk := w.getD k 0
    let p2 := w.getD 2 0
    bif decide (0 < r) && decide (μ n pk k + 2 * (2 : ℚ) ^ (-(k : ℤ)) < r) then
      Nat.pair n m
    else
      Nat.pair p2 (encodeRat 1)
  have hout_comp : Computable₂ out := by
    have hn : Computable fun q : List ℕ × ℕ ↦ q.2.unpair.1.unpair.1 :=
      (Computable.fst.comp (Computable.unpair.comp
        (Computable.fst.comp (Computable.unpair.comp Computable.snd)))).of_eq fun _ ↦ rfl
    have hm : Computable fun q : List ℕ × ℕ ↦ q.2.unpair.1.unpair.2 :=
      (Computable.snd.comp (Computable.unpair.comp
        (Computable.fst.comp (Computable.unpair.comp Computable.snd)))).of_eq fun _ ↦ rfl
    have hk : Computable fun q : List ℕ × ℕ ↦ q.2.unpair.2 :=
      (Computable.snd.comp (Computable.unpair.comp Computable.snd)).of_eq fun _ ↦ rfl
    have hr : Computable fun q : List ℕ × ℕ ↦ Denumerable.ofNat ℚ q.2.unpair.1.unpair.2 :=
      ((Computable.ofNat ℚ).comp hm).of_eq fun _ ↦ rfl
    have hpk : Computable fun q : List ℕ × ℕ ↦ q.1.getD q.2.unpair.2 0 :=
      ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst hk).of_eq fun _ ↦ rfl
    have hp2 : Computable fun q : List ℕ × ℕ ↦ q.1.getD 2 0 :=
      ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst (Computable.const 2)).of_eq
        fun _ ↦ rfl
    have hμq : Computable fun q : List ℕ × ℕ ↦
        μ q.2.unpair.1.unpair.1 (q.1.getD q.2.unpair.2 0) q.2.unpair.2 :=
      (hμ_comp.comp ((hn.pair hpk).pair hk)).of_eq fun _ ↦ rfl
    have h2k : Computable fun q : List ℕ × ℕ ↦
        (2 : ℚ) * (2 : ℚ) ^ (-(q.2.unpair.2 : ℤ)) :=
      (computable_rat_mul.comp (Computable.const (2 : ℚ))
        (computable_rat_zpow.comp (Computable.const (2 : ℚ))
          (computable_neg_int hk))).of_eq fun _ ↦ rfl
    have hlhs : Computable fun q : List ℕ × ℕ ↦
        μ q.2.unpair.1.unpair.1 (q.1.getD q.2.unpair.2 0) q.2.unpair.2 +
          2 * (2 : ℚ) ^ (-(q.2.unpair.2 : ℤ)) :=
      (computable_rat_add.comp hμq h2k).of_eq fun _ ↦ rfl
    have hcond1 : Computable fun q : List ℕ × ℕ ↦
        decide ((0 : ℚ) < Denumerable.ofNat ℚ q.2.unpair.1.unpair.2) :=
      (computable_decide_rat_lt.comp ((Computable.const (0 : ℚ)).pair hr)).of_eq fun _ ↦ rfl
    have hcond2 : Computable fun q : List ℕ × ℕ ↦
        decide (μ q.2.unpair.1.unpair.1 (q.1.getD q.2.unpair.2 0) q.2.unpair.2 +
          2 * (2 : ℚ) ^ (-(q.2.unpair.2 : ℤ)) < Denumerable.ofNat ℚ q.2.unpair.1.unpair.2) :=
      (computable_decide_rat_lt.comp (hlhs.pair hr)).of_eq fun _ ↦ rfl
    have hcond : Computable fun q : List ℕ × ℕ ↦
        decide ((0 : ℚ) < Denumerable.ofNat ℚ q.2.unpair.1.unpair.2) &&
          decide (μ q.2.unpair.1.unpair.1 (q.1.getD q.2.unpair.2 0) q.2.unpair.2 +
            2 * (2 : ℚ) ^ (-(q.2.unpair.2 : ℤ)) < Denumerable.ofNat ℚ q.2.unpair.1.unpair.2) :=
      (Primrec.and.to_comp.comp hcond1 hcond2).of_eq fun _ ↦ rfl
    have hpair1 : Computable fun q : List ℕ × ℕ ↦
        Nat.pair q.2.unpair.1.unpair.1 q.2.unpair.1.unpair.2 :=
      (Primrec₂.natPair.to_comp.comp hn hm).of_eq fun _ ↦ rfl
    have hpair2 : Computable fun q : List ℕ × ℕ ↦
        Nat.pair (q.1.getD 2 0) (encodeRat 1) :=
      (Primrec₂.natPair.to_comp.comp hp2 (Computable.const (encodeRat 1))).of_eq fun _ ↦ rfl
    exact Computable₂.mk <| (Computable.cond hcond hpair1 hpair2).of_eq fun _ ↦ rfl
  let F : (ℕ → ℕ) → (ℕ → ℕ) := fun p idx ↦
    let n := idx.unpair.1.unpair.1
    let m := idx.unpair.1.unpair.2
    let k := idx.unpair.2
    let r := Denumerable.ofNat ℚ m
    bif decide (0 < r) && decide (μ n (p k) k + 2 * (2 : ℚ) ^ (-(k : ℤ)) < r) then
      Nat.pair n m
    else
      Nat.pair (p 2) (encodeRat 1)
  have hreq_comp : Computable₂ req :=
    Computable₂.mk <| (Computable.succ.comp (Primrec.nat_max.to_comp.comp
      (Computable.snd.comp (Computable.unpair.comp Computable.snd))
      (Computable.const 2))).of_eq fun _ ↦ rfl
  have hF : IsType2Computable (fun p : ℕ → ℕ ↦ Part.some (F p)) :=
    IsType2Computable.of_req_out hreq_comp hout_comp (fun _ _ _ _ _ ↦ rfl)
      (fun u v idx huv hlen ↦ by
        dsimp only [out, req] at hlen ⊢
        have hku : idx.unpair.2 < u.length := lt_of_le_of_lt (le_max_left _ _) hlen
        have h2u : 2 < u.length := lt_of_le_of_lt (le_max_right _ _) hlen
        have hkv : idx.unpair.2 < v.length := lt_of_lt_of_le hku huv.length_le
        have h2v : 2 < v.length := lt_of_lt_of_le h2u huv.length_le
        rw [list_getD_eq_getElem hkv 0, list_getD_eq_getElem hku 0,
          list_getD_eq_getElem h2v 0, list_getD_eq_getElem h2u 0,
          huv.getElem hku, huv.getElem h2u])
      (fun p idx ↦ ⟨max idx.unpair.2 2 + 1, le_rfl, by
        dsimp only [out, F]
        rw [getD_prefixWord p (Nat.lt_succ_of_le (le_max_left _ _)) 0,
          getD_prefixWord p (Nat.lt_succ_of_le (le_max_right _ _)) 0]⟩)
  refine computablyTranslates_iff_subset.mpr
    ⟨_, hF, fun p _ ↦ ⟨F p, Part.mem_some _, fun x hx ↦ ?_⟩⟩
  rw [MultiRepresentation.mem_ofRepresentation_iff] at hx
  rw [M.ballNumbering.mem_rhoMax_iff M.coversUniv_ballNumbering]
  ext b
  refine ⟨?_, ?_⟩
  · rintro ⟨idx, rfl⟩
    dsimp only [F]
    set n := idx.unpair.1.unpair.1
    set m := idx.unpair.1.unpair.2
    set k := idx.unpair.2
    set r := Denumerable.ofNat ℚ m
    by_cases hcond : 0 < r ∧ μ n (p k) k + 2 * (2 : ℚ) ^ (-(k : ℤ)) < r
    · have hbool : (decide (0 < r) &&
          decide (μ n (p k) k + 2 * (2 : ℚ) ^ (-(k : ℤ)) < r)) = true := by
        rw [decide_eq_true hcond.1, decide_eq_true hcond.2, Bool.and_self]
      rw [hbool, Bool.cond_true]
      have hdom : Nat.pair n m ∈ M.ballNumbering.dom :=
        M.pair_mem_dom_ballNumbering_iff.mpr ⟨htot' n, hcond.1⟩
      refine ⟨hdom, ?_⟩
      rw [M.setAt_ballNumbering_pair hdom, Metric.mem_ball, dist_comm]
      have hptn : M.pt n (M.pair_mem_dom_ballNumbering_iff.mp hdom).1 = M.pt n (htot' n) :=
        pt_eq_of_eq M rfl _ _
      rw [hptn]
      have happrox := (abs_sub_le_iff.mp (hμ_approx n (p k) k)).1
      have hpt := M.dist_pt_le_of_mem_cauchyRep hx k (htot' (p k))
      have hlt_real : (μ n (p k) k : ℝ) + 2 * (2 : ℝ) ^ (-(k : ℤ)) < (r : ℝ) := by
        have h := Rat.cast_lt (K := ℝ).mpr hcond.2
        rwa [Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_zpow, Rat.cast_ofNat] at h
      calc
        dist (M.pt n (htot' n)) x
            ≤ dist (M.pt n (htot' n)) (M.pt (p k) (htot' (p k))) +
                dist (M.pt (p k) (htot' (p k))) x := dist_triangle _ _ _
        _ ≤ ((μ n (p k) k : ℝ) + (2 : ℝ) ^ (-(k : ℤ))) + (2 : ℝ) ^ (-(k : ℤ)) :=
              add_le_add (by linarith) hpt
        _ = (μ n (p k) k : ℝ) + 2 * (2 : ℝ) ^ (-(k : ℤ)) := by ring
        _ < (r : ℝ) := hlt_real
    · have hbool : (decide (0 < r) &&
          decide (μ n (p k) k + 2 * (2 : ℚ) ^ (-(k : ℤ)) < r)) = false := by
        by_cases hr0 : 0 < r
        · have hnot : ¬ μ n (p k) k + 2 * (2 : ℚ) ^ (-(k : ℤ)) < r := fun hlt ↦ hcond ⟨hr0, hlt⟩
          rw [decide_eq_false hnot, Bool.and_false]
        · rw [decide_eq_false hr0, Bool.false_and]
      rw [hbool, Bool.cond_false]
      have hdom : Nat.pair (p 2) (encodeRat 1) ∈ M.ballNumbering.dom := by
        rw [M.pair_mem_dom_ballNumbering_iff, ofNat_encodeRat]
        exact ⟨htot' (p 2), by norm_num⟩
      refine ⟨hdom, ?_⟩
      rw [M.setAt_ballNumbering_pair hdom, Metric.mem_ball, dist_comm]
      have hpt2 : M.pt (p 2) (M.pair_mem_dom_ballNumbering_iff.mp hdom).1 =
          M.pt (p 2) (htot' (p 2)) :=
        pt_eq_of_eq M rfl _ _
      rw [hpt2, ofNat_encodeRat, Rat.cast_one]
      have hpt := M.dist_pt_le_of_mem_cauchyRep hx 2 (htot' (p 2))
      have h2 : (2 : ℝ) ^ (-((2 : ℕ) : ℤ)) = 1 / 4 := by norm_num
      rw [h2] at hpt
      linarith
  · rintro ⟨hb, hxb⟩
    rw [M.setAt_ballNumbering, Metric.mem_ball, M.center_def, M.radius_def] at hxb
    set n := b.unpair.1
    set m := b.unpair.2
    set r := Denumerable.ofNat ℚ m
    have hr_pos : 0 < r := (M.mem_dom_ballNumbering_iff.mp hb).2
    have hδ : 0 < (r : ℝ) - dist x (M.pt n (M.mem_dom_ballNumbering_iff.mp hb).1) :=
      sub_pos.mpr hxb
    obtain ⟨k, hk⟩ := exists_two_pow_neg_lt
      (ε := ((r : ℝ) - dist x (M.pt n (M.mem_dom_ballNumbering_iff.mp hb).1)) / 4) (by linarith)
    let idx := Nat.pair (Nat.pair n m) k
    refine ⟨idx, ?_⟩
    dsimp only [F]
    have hunp : idx.unpair.1.unpair.1 = n ∧ idx.unpair.1.unpair.2 = m ∧ idx.unpair.2 = k := by
      simp [idx]
    rw [hunp.1, hunp.2.1, hunp.2.2]
    have hlt_real : (μ n (p k) k : ℝ) + 2 * (2 : ℝ) ^ (-(k : ℤ)) < (r : ℝ) := by
      have hptn : M.pt n (M.mem_dom_ballNumbering_iff.mp hb).1 = M.pt n (htot' n) :=
        pt_eq_of_eq M rfl _ _
      rw [hptn] at hxb hk
      have happrox := (abs_sub_le_iff.mp (hμ_approx n (p k) k)).2
      have hpt := M.dist_pt_le_of_mem_cauchyRep hx k (htot' (p k))
      have htri := dist_triangle (M.pt n (htot' n)) x (M.pt (p k) (htot' (p k)))
      rw [dist_comm (M.pt n (htot' n)) x, dist_comm x (M.pt (p k) (htot' (p k)))] at htri
      linarith
    have hlt_rat : μ n (p k) k + 2 * (2 : ℚ) ^ (-(k : ℤ)) < r := by
      rw [← Rat.cast_lt (K := ℝ), Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_zpow,
        Rat.cast_ofNat]
      exact hlt_real
    have hbool : (decide (0 < r) &&
        decide (μ n (p k) k + 2 * (2 : ℚ) ^ (-(k : ℤ)) < r)) = true := by
      rw [decide_eq_true hr_pos, decide_eq_true hlt_rat, Bool.and_self]
    rw [hbool, Bool.cond_true]
    simp [n, m, Nat.pair_unpair]

end ComputableMetricSpace

end Papers.arxiv_2311_15861
