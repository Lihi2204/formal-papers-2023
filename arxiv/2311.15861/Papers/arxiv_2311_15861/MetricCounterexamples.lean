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
public import Papers.arxiv_2311_15861.MetricCauchy

import Mathlib.Computability.PartrecCode
import TauCeti.Computability.Primrec.List
import TauCeti.Computability.RE

/-!
# Metric Counterexamples, Subspace Non-Computability, and Representation Hierarchy

This module formalizes the halting-set interval space `haltingIntervalSet` and its effectively
separable computable metric space structure `haltingIntervalCMS`, the non-effectively-separable
complement-of-halting metric space `nonHaltingCMS`, the strict separation counterexamples of
Propositions 4.4, 5.3, and 5.6 and Corollary 4.5, and the complete representation reduction
hierarchy of Theorem 5.1 from Emmanuel Rauzy, *Multi-representation associated to the numbering
of a subbasis and formal inclusion relations* (`arXiv:2311.15861`, Logical Methods in Computer
Science 21(3):29, 2025), proved under standard Lean axioms.

## Main declarations

- `haltingIntervalSet`, `haltingIntervalCMS`, `isEffectivelySeparable_haltingIntervalCMS`:
  the halting-interval subspace of `ℝ` and its effectively separable computable metric space
  structure.
- `cauchyRep_haltingInterval_computablyEquiv_restrict_cauchyRepReal`,
  `cauchyRep_haltingInterval_computablyEquiv_restrict_rhoMin_gammaSubbasis`:
  computable equivalence between `haltingIntervalCMS.cauchyRep` and the subspace restriction of
  `cauchyRepReal` and `gammaSubbasis.rhoMin`.
- `not_computablyTranslates_restrict_rhoMin_gammaSubbasis_haltingInterval_cauchyRep`,
  `not_computablyTranslates_rhoMin_ballNumbering_haltingInterval_cauchyRep`,
  `not_computablyTranslates_rhoMin_cauchyRep_general` (Proposition 5.3).
- `isMultiComputable_subtypeVal_iff_computablyTranslates_restrict`,
  `not_isMultiComputable_subtypeVal_rhoMin_haltingInterval`,
  `not_forall_isMultiComputable_subtypeVal_rhoMin` (Proposition 4.4),
  `not_computablyEquiv_restrict_rhoMin_gammaSubbasis_haltingInterval`,
  `not_forall_restrict_rhoMin_computablyEquiv` (Corollary 4.5).
- `nonHaltingSet`, `nonHaltingCMS`, `not_exists_isComputablePoint_rhoMax_nonHalting`,
  `exists_isComputablePoint_cauchyRep_nonHalting`,
  `not_computablyTranslates_cauchyRep_rhoMax_nonHalting`,
  `not_forall_computablyTranslates_cauchyRep_rhoMax` (Proposition 5.6).
- `computableMetricSpace_rep_hierarchy_pos`, `effectivelySeparableCMS_rep_hierarchy_pos`,
  `computableMetricSpace_rep_hierarchy`, `effectivelySeparableCMS_rep_hierarchy` (Theorem 5.1).

## Source correspondence

- `NoteRPZ.tex` Section 4.1 (`prop:The-embedding-not-computable min rpz `, L995–1009) and
  Section 5 (`sec:Metric-spaces-and`, Theorem 5.1 L1020–1033, Proposition 5.3 L1058–1113,
  proof of Proposition 4.4 & Corollary 4.5 L1115–1129, Proposition 5.6 L1165–1184).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2311_15861

open Weihrauch Computability
open scoped Topology

/-! ## Private arithmetic, bounded search, and metric computability helpers -/

private abbrev encodeRat (q : ℚ) : ℕ := @Encodable.encode ℚ Primcodable.toEncodable q

private theorem ofNat_encodeRat (q : ℚ) : Denumerable.ofNat ℚ (encodeRat q) = q :=
  Denumerable.ofNat_encode q

private theorem list_getD_eq_getElem {α : Type*} {l : List α} {i : ℕ}
    (hi : i < l.length) (a : α) :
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

private theorem computable_neg_add_three_int {α : Type*} [Primcodable α] {f : α → ℕ}
    (hf : Computable f) :
    Computable fun a ↦ -((f a : ℤ) + 3) :=
  (primrec_int_neg.to_comp.comp
    (primrec_int_add.to_comp.comp (primrec_int_ofNat.to_comp.comp hf)
      (Computable.const (3 : ℤ)))).of_eq fun a ↦ by
    simp [Int.ofNat_eq_natCast]

private theorem exists_two_pow_neg_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, (2 : ℝ) ^ (-(k : ℤ)) < ε := by
  have htend : Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℤ))) Filter.atTop (𝓝 0) := by
    simpa only [zpow_neg, zpow_natCast, inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num)
  exact (htend.eventually (gt_mem_nhds hε)).exists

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

private theorem prependWord_prefixWord_lt (f g₀ : ℕ → ℕ) {N i : ℕ} (hi : i < N) :
    PiNat.prependWord (prefixWord f N) g₀ i = f i := by
  have hi' : i < (prefixWord f N).length := by simpa using hi
  rw [PiNat.prependWord_apply_of_lt hi', getElem_prefixWord]

private theorem prependWord_prefixWord_add (f g₀ : ℕ → ℕ) (N i : ℕ) :
    PiNat.prependWord (prefixWord f N) g₀ (N + i) = g₀ i := by
  have h := PiNat.prependWord_apply_length_add (prefixWord f N) g₀ i
  rwa [length_prefixWord] at h

private theorem setAt_eq_of_eq {X : Type*} (S : NumberedSubbasis X) {n m : ℕ} (h : n = m)
    (hn : n ∈ S.dom) (hm : m ∈ S.dom) : S.setAt n hn = S.setAt m hm := by
  subst h; rfl

private theorem dist_computable_of_ratMap {A : Set ℝ} {D : Set A} (ν : Numbering D)
    {coord : ℕ → ℚ} (hcoord_comp : Computable coord)
    (hcoord_eq : ∀ (n : ℕ) (hn : n ∈ ν.dom), (ν.eval n hn).1.1 = (coord n : ℝ)) :
    IsComputableMap (ν.toRepresentation.prod ν.toRepresentation) cauchyRepReal
      ((fun p : D × D ↦ dist p.1.1 p.2.1) : D × D →. ℝ) := by
  let out : List ℕ → ℕ → ℕ := fun w _ ↦
    encodeRat |coord (w.getD 0 0) - coord (w.getD 1 0)|
  let F : (ℕ → ℕ) → (ℕ → ℕ) := fun w _ ↦ encodeRat |coord (w 0) - coord (w 1)|
  have hout_comp : Computable₂ out :=
    (Computable.encode.comp
      (computable_rat_abs.comp
        (computable_rat_sub.comp
          (hcoord_comp.comp
            ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst (Computable.const 0)))
          (hcoord_comp.comp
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
  obtain ⟨_, hn1, h1⟩ := ν.mem_toRepresentation_iff.mp hp.1
  obtain ⟨_, hn2, h2⟩ := ν.mem_toRepresentation_iff.mp hp.2
  have he1 : (evenSubseq w 0) = w 0 := by simp [Weihrauch.evenSubseq_apply]
  have he2 : (oddSubseq w 0) = w 1 := by simp [Weihrauch.oddSubseq_apply]
  have hdom1 : w 0 ∈ ν.dom := he1 ▸ hn1
  have hdom2 : w 1 ∈ ν.dom := he2 ▸ hn2
  have hp1 : p.1.1.1 = (coord (w 0) : ℝ) := by
    have hsub := congrArg (fun a : D ↦ a.1.1) h1
    rw [← hsub, ← hcoord_eq (w 0) hdom1]
    congr 1
  have hp2 : p.2.1.1 = (coord (w 1) : ℝ) := by
    have hsub := congrArg (fun a : D ↦ a.1.1) h2
    rw [← hsub, ← hcoord_eq (w 1) hdom2]
    congr 1
  refine ⟨F w, Part.mem_some _, mem_cauchyRepReal_of_abs_sub_le fun m ↦ ?_⟩
  have hdist : dist p.1.1 p.2.1 = ((|coord (w 0) - coord (w 1)| : ℚ) : ℝ) := by
    change |p.1.1.1 - p.2.1.1| = _
    rw [hp1, hp2, ← Rat.cast_sub, ← Rat.cast_abs]
  dsimp only [F]
  rw [ofNat_encodeRat, hdist, sub_self, abs_zero]
  exact (zpow_pos (by norm_num) _).le

/-! ## The halting-interval computable metric space `haltingIntervalSet` -/

/-- Halting-interval subset of `ℝ`: `[n - 1/2, n + 1/2]` when `n` belongs to the diagonal halting
set `Nat.Partrec.diagonalHaltingSet`, and the isolated singleton `{n}` otherwise. -/
noncomputable def haltingIntervalSet : Set ℝ :=
  (⋃ n ∈ Nat.Partrec.diagonalHaltingSet, Set.Icc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2)) ∪
    ⋃ n ∈ (Nat.Partrec.diagonalHaltingSet)ᶜ, {(n : ℝ)}

theorem haltingIntervalSet_def :
    haltingIntervalSet =
      (⋃ n ∈ Nat.Partrec.diagonalHaltingSet, Set.Icc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2)) ∪
        ⋃ n ∈ (Nat.Partrec.diagonalHaltingSet)ᶜ, {(n : ℝ)} := by rfl

@[simp, grind =]
theorem mem_haltingIntervalSet_iff {x : ℝ} :
    x ∈ haltingIntervalSet ↔
      (∃ n ∈ Nat.Partrec.diagonalHaltingSet, (n : ℝ) - 1 / 2 ≤ x ∧ x ≤ (n : ℝ) + 1 / 2) ∨
        ∃ n : ℕ, n ∉ Nat.Partrec.diagonalHaltingSet ∧ x = (n : ℝ) := by
  simp only [haltingIntervalSet, Set.mem_union, Set.mem_iUnion, Set.mem_Icc, Set.mem_compl_iff,
    Set.mem_singleton_iff, exists_prop]

private theorem natCast_mem_haltingIntervalSet (n : ℕ) : (n : ℝ) ∈ haltingIntervalSet := by
  by_cases hn : n ∈ Nat.Partrec.diagonalHaltingSet
  · exact mem_haltingIntervalSet_iff.mpr (Or.inl ⟨n, hn, by linarith, by linarith⟩)
  · exact mem_haltingIntervalSet_iff.mpr (Or.inr ⟨n, hn, rfl⟩)

private theorem mem_haltingIntervalSet_Ioo_half_iff {n : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ioo ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2)) :
    x ∈ haltingIntervalSet ↔ n ∈ Nat.Partrec.diagonalHaltingSet ∨ x = (n : ℝ) := by
  refine ⟨fun hxA ↦ ?_, fun h ↦ ?_⟩
  · rcases mem_haltingIntervalSet_iff.mp hxA with ⟨m, hmK, hmL, hmR⟩ | ⟨m, _, rfl⟩
    · have hmn : m = n := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
          linarith [hx.1]
        · have hle : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
          linarith [hx.2]
      exact Or.inl (hmn ▸ hmK)
    · have hmn : m = n := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
          linarith [hx.1]
        · have hle : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
          linarith [hx.2]
      exact Or.inr (congrArg Nat.cast hmn)
  · rcases h with hnK | rfl
    · exact mem_haltingIntervalSet_iff.mpr (Or.inl ⟨n, hnK, hx.1.le, hx.2.le⟩)
    · exact natCast_mem_haltingIntervalSet n

private def haltsAtStep (n s : ℕ) : Bool :=
  (Nat.Partrec.Code.evaln s (Denumerable.ofNat Nat.Partrec.Code n) n).isSome

private theorem primrec₂_haltsAtStep : Primrec₂ haltsAtStep :=
  (Primrec.option_isSome.comp
    (Nat.Partrec.Code.primrec_evaln.comp
      ((Primrec.snd.pair ((Primrec.ofNat Nat.Partrec.Code).comp Primrec.fst)).pair
        Primrec.fst))).to₂

private theorem haltsAtStep_zero (n : ℕ) : haltsAtStep n 0 = false := by
  dsimp only [haltsAtStep]
  cases h : Nat.Partrec.Code.evaln 0 (Denumerable.ofNat Nat.Partrec.Code n) n with
  | none => rfl
  | some y => exact absurd (Nat.Partrec.Code.evaln_bound h) (Nat.not_lt_zero _)

private theorem mem_diagonalHaltingSet_of_haltsAtStep {n s : ℕ} (h : haltsAtStep n s = true) :
    n ∈ Nat.Partrec.diagonalHaltingSet := by
  rw [Nat.Partrec.mem_diagonalHaltingSet]
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h
  exact Part.dom_iff_mem.mpr ⟨y, Nat.Partrec.Code.evaln_sound hy⟩

private theorem exists_haltsAtStep_of_mem_diagonalHaltingSet {n : ℕ}
    (hn : n ∈ Nat.Partrec.diagonalHaltingSet) :
    ∃ s : ℕ, haltsAtStep n s = true := by
  rw [Nat.Partrec.mem_diagonalHaltingSet, Part.dom_iff_mem] at hn
  obtain ⟨y, hy⟩ := hn
  obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.mp hy
  exact ⟨s, Option.isSome_iff_exists.mpr ⟨y, hs⟩⟩

private def ratOfHaltingCode (k : ℕ) : ℚ :=
  let n := k.unpair.1
  let q := Denumerable.ofNat ℚ k.unpair.2.unpair.1
  let s := k.unpair.2.unpair.2
  bif decide ((n : ℚ) - 1 / 2 ≤ q) && decide (q ≤ (n : ℚ) + 1 / 2) && haltsAtStep n s then q
  else (n : ℚ)

private theorem computable_ratOfHaltingCode : Computable ratOfHaltingCode := by
  have hn : Computable fun k : ℕ ↦ k.unpair.1 := Computable.fst.comp Computable.unpair
  have hq : Computable fun k : ℕ ↦ Denumerable.ofNat ℚ k.unpair.2.unpair.1 :=
    (Computable.ofNat ℚ).comp
      (Computable.fst.comp (Computable.unpair.comp (Computable.snd.comp Computable.unpair)))
  have hs : Computable fun k : ℕ ↦ k.unpair.2.unpair.2 :=
    Computable.snd.comp (Computable.unpair.comp (Computable.snd.comp Computable.unpair))
  have hnq : Computable fun k : ℕ ↦ (k.unpair.1 : ℚ) := computable_rat_ofNat.comp hn
  have hlo : Computable fun k : ℕ ↦
      decide ((k.unpair.1 : ℚ) - 1 / 2 ≤ Denumerable.ofNat ℚ k.unpair.2.unpair.1) :=
    (computable_decide_rat_le.comp
      ((computable_rat_sub.comp hnq (Computable.const (1 / 2 : ℚ))).pair hq)).of_eq fun _ ↦ rfl
  have hhi : Computable fun k : ℕ ↦
      decide (Denumerable.ofNat ℚ k.unpair.2.unpair.1 ≤ (k.unpair.1 : ℚ) + 1 / 2) :=
    (computable_decide_rat_le.comp
      (hq.pair (computable_rat_add.comp hnq (Computable.const (1 / 2 : ℚ))))).of_eq fun _ ↦ rfl
  have hhalt : Computable fun k : ℕ ↦ haltsAtStep k.unpair.1 k.unpair.2.unpair.2 :=
    (primrec₂_haltsAtStep.to_comp.comp hn hs).of_eq fun _ ↦ rfl
  have hcond : Computable fun k : ℕ ↦
      decide ((k.unpair.1 : ℚ) - 1 / 2 ≤ Denumerable.ofNat ℚ k.unpair.2.unpair.1) &&
        decide (Denumerable.ofNat ℚ k.unpair.2.unpair.1 ≤ (k.unpair.1 : ℚ) + 1 / 2) &&
        haltsAtStep k.unpair.1 k.unpair.2.unpair.2 :=
    (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp hlo hhi) hhalt).of_eq fun _ ↦ rfl
  exact (Computable.cond hcond hq hnq).of_eq fun _ ↦ rfl

private theorem ratOfHaltingCode_mem_haltingIntervalSet (k : ℕ) :
    (ratOfHaltingCode k : ℝ) ∈ haltingIntervalSet := by
  dsimp only [ratOfHaltingCode]
  cases hcond : decide ((k.unpair.1 : ℚ) - 1 / 2 ≤ Denumerable.ofNat ℚ k.unpair.2.unpair.1) &&
      decide (Denumerable.ofNat ℚ k.unpair.2.unpair.1 ≤ (k.unpair.1 : ℚ) + 1 / 2) &&
      haltsAtStep k.unpair.1 k.unpair.2.unpair.2
  · simp only [Bool.cond_false, Rat.cast_natCast]
    exact natCast_mem_haltingIntervalSet _
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    have hlo : (k.unpair.1 : ℝ) - 1 / 2 ≤ (Denumerable.ofNat ℚ k.unpair.2.unpair.1 : ℝ) := by
      have h := Rat.cast_le (K := ℝ).mpr hcond.1.1
      rwa [Rat.cast_sub, Rat.cast_natCast, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h
    have hhi : (Denumerable.ofNat ℚ k.unpair.2.unpair.1 : ℝ) ≤ (k.unpair.1 : ℝ) + 1 / 2 := by
      have h := Rat.cast_le (K := ℝ).mpr hcond.1.2
      rwa [Rat.cast_add, Rat.cast_natCast, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h
    simp only [Bool.cond_true]
    exact mem_haltingIntervalSet_iff.mpr
      (Or.inl ⟨k.unpair.1, mem_diagonalHaltingSet_of_haltsAtStep hcond.2, hlo, hhi⟩)

private def haltingCodeNat (n : ℕ) : ℕ := Nat.pair n (Nat.pair 0 0)

private theorem computable_haltingCodeNat : Computable haltingCodeNat :=
  Primrec₂.natPair.to_comp.comp Computable.id (Computable.const (Nat.pair 0 0))

private theorem ratOfHaltingCode_haltingCodeNat (n : ℕ) :
    ratOfHaltingCode (haltingCodeNat n) = (n : ℚ) := by
  dsimp only [ratOfHaltingCode, haltingCodeNat]
  rw [Nat.unpair_pair, Nat.unpair_pair, haltsAtStep_zero, Bool.and_false, Bool.cond_false]

private def haltingIntervalDenseSet : Set haltingIntervalSet :=
  {x : haltingIntervalSet | ∃ q : ℚ, (q : ℝ) = x.1}

private theorem dense_haltingIntervalDenseSet : Dense haltingIntervalDenseSet := by
  rw [Metric.dense_iff]
  intro x ε hε
  rcases mem_haltingIntervalSet_iff.mp x.2 with ⟨n, hnK, hnL, hnR⟩ | ⟨n, _, hxn⟩
  · by_cases hxle : x.1 ≤ (n : ℝ)
    · obtain ⟨q, hxq, hq_hi⟩ := exists_rat_btwn
        (show x.1 < min (x.1 + ε) ((n : ℝ) + 1 / 2) from lt_min (by linarith) (by linarith))
      have hqL : (n : ℝ) - 1 / 2 ≤ (q : ℝ) := le_trans hnL hxq.le
      have hqR : (q : ℝ) ≤ (n : ℝ) + 1 / 2 := le_trans hq_hi.le (min_le_right _ _)
      have hq_mem : (q : ℝ) ∈ haltingIntervalSet :=
        mem_haltingIntervalSet_iff.mpr (Or.inl ⟨n, hnK, hqL, hqR⟩)
      refine ⟨⟨(q : ℝ), hq_mem⟩, ?_, ⟨q, rfl⟩⟩
      rw [Metric.mem_ball]
      change |(q : ℝ) - x.1| < ε
      rw [abs_of_pos (sub_pos.mpr hxq)]
      linarith [hq_hi.trans_le (min_le_left _ _)]
    · push Not at hxle
      obtain ⟨q, hq_lo, hqx⟩ := exists_rat_btwn
        (show max (x.1 - ε) ((n : ℝ) - 1 / 2) < x.1 from max_lt (by linarith) (by linarith))
      have hqL : (n : ℝ) - 1 / 2 ≤ (q : ℝ) := le_trans (le_max_right _ _) hq_lo.le
      have hqR : (q : ℝ) ≤ (n : ℝ) + 1 / 2 := le_trans hqx.le hnR
      have hq_mem : (q : ℝ) ∈ haltingIntervalSet :=
        mem_haltingIntervalSet_iff.mpr (Or.inl ⟨n, hnK, hqL, hqR⟩)
      refine ⟨⟨(q : ℝ), hq_mem⟩, ?_, ⟨q, rfl⟩⟩
      rw [Metric.mem_ball]
      change |(q : ℝ) - x.1| < ε
      rw [abs_of_neg (sub_neg.mpr hqx)]
      linarith [le_max_left (x.1 - ε) ((n : ℝ) - 1 / 2) |>.trans_lt hq_lo]
  · refine ⟨x, ?_, ⟨(n : ℚ), by simp [hxn]⟩⟩
    simpa [Metric.mem_ball, dist_self] using hε

private def haltingIntervalNumbering : Numbering haltingIntervalDenseSet where
  toPFun k :=
    Part.some ⟨⟨(ratOfHaltingCode k : ℝ), ratOfHaltingCode_mem_haltingIntervalSet k⟩,
      ratOfHaltingCode k, rfl⟩
  surjective := fun ⟨x, q, hqx⟩ ↦ by
    rcases mem_haltingIntervalSet_iff.mp x.2 with ⟨n, hnK, hnL, hnR⟩ | ⟨n, _, hxn⟩
    · obtain ⟨s, hs⟩ := exists_haltsAtStep_of_mem_diagonalHaltingSet hnK
      let k := Nat.pair n (Nat.pair (encodeRat q) s)
      have hrat : ratOfHaltingCode k = q := by
        dsimp only [ratOfHaltingCode, k]
        rw [Nat.unpair_pair, Nat.unpair_pair, ofNat_encodeRat]
        have hlo : (n : ℚ) - 1 / 2 ≤ q := by
          rw [← Rat.cast_le (K := ℝ), Rat.cast_sub, Rat.cast_natCast, Rat.cast_div, Rat.cast_one,
            Rat.cast_ofNat, hqx]
          exact hnL
        have hhi : q ≤ (n : ℚ) + 1 / 2 := by
          rw [← Rat.cast_le (K := ℝ), Rat.cast_add, Rat.cast_natCast, Rat.cast_div, Rat.cast_one,
            Rat.cast_ofNat, hqx]
          exact hnR
        rw [decide_eq_true hlo, decide_eq_true hhi, hs]
        rfl
      refine ⟨k, Part.mem_some_iff.mpr (Subtype.ext (Subtype.ext ?_))⟩
      change x.1 = (ratOfHaltingCode k : ℝ)
      rw [hrat, hqx]
    · refine ⟨haltingCodeNat n, Part.mem_some_iff.mpr (Subtype.ext (Subtype.ext ?_))⟩
      change x.1 = (ratOfHaltingCode (haltingCodeNat n) : ℝ)
      rw [ratOfHaltingCode_haltingCodeNat, Rat.cast_natCast, hxn]

/-- Computable metric space structure on `haltingIntervalSet` whose dense set consists of all
rational-coordinate points in `haltingIntervalSet`, with a total numbering checking halting within
`s` steps and defaulting to `n`. -/
def haltingIntervalCMS : ComputableMetricSpace haltingIntervalSet where
  denseSet := haltingIntervalDenseSet
  dense := dense_haltingIntervalDenseSet
  numbering := haltingIntervalNumbering
  dist_computable :=
    dist_computable_of_ratMap haltingIntervalNumbering computable_ratOfHaltingCode fun n hn ↦ by
      have heq := Part.mem_unique (haltingIntervalNumbering.eval_mem hn) (Part.mem_some _)
      exact congrArg (fun a : haltingIntervalDenseSet ↦ a.1.1) heq

private theorem haltingIntervalCMS_dom (k : ℕ) : k ∈ haltingIntervalCMS.numbering.dom :=
  haltingIntervalCMS.numbering.mem_dom_iff.mpr (Part.dom_iff_mem.mpr ⟨_, Part.mem_some _⟩)

private theorem haltingIntervalCMS_pt (k : ℕ) (hk : k ∈ haltingIntervalCMS.numbering.dom) :
    (haltingIntervalCMS.pt k hk).1 = (ratOfHaltingCode k : ℝ) := by
  rw [haltingIntervalCMS.pt_def]
  exact congrArg (fun a : haltingIntervalDenseSet ↦ a.1.1)
    (Part.mem_unique (haltingIntervalCMS.numbering.eval_mem hk) (Part.mem_some _))

/-- `haltingIntervalCMS` is effectively separable (its dense-set numbering is total). -/
theorem isEffectivelySeparable_haltingIntervalCMS :
    haltingIntervalCMS.IsEffectivelySeparable := by
  rw [ComputableMetricSpace.isEffectivelySeparable_iff]
  exact haltingIntervalCMS_dom

/-! ## Equivalence of `haltingIntervalCMS.cauchyRep` with `cauchyRepReal.restrict` -/

private theorem clamp_rat_sub_le_abs {n : ℕ} {q : ℚ} {x : ℝ}
    (hxL : (n : ℝ) - 1 / 2 ≤ x) (hxR : x ≤ (n : ℝ) + 1 / 2) :
    |((min (max q ((n : ℚ) - 1 / 2)) ((n : ℚ) + 1 / 2) : ℚ) : ℝ) - (q : ℝ)| ≤ |x - (q : ℝ)| := by
  simp only [Rat.cast_min, Rat.cast_max, Rat.cast_sub, Rat.cast_natCast, Rat.cast_add,
    Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  rcases le_total (q : ℝ) ((n : ℝ) - 1 / 2) with hqL | hqL
  · have hmax : max (q : ℝ) ((n : ℝ) - 1 / 2) = (n : ℝ) - 1 / 2 := max_eq_right hqL
    have hmin : min ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) = (n : ℝ) - 1 / 2 :=
      min_eq_left (by linarith)
    rw [hmax, hmin, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rcases le_total ((n : ℝ) + 1 / 2) (q : ℝ) with hqR | hqR
    · have hmax : max (q : ℝ) ((n : ℝ) - 1 / 2) = (q : ℝ) := max_eq_left (by linarith)
      have hmin : min (q : ℝ) ((n : ℝ) + 1 / 2) = (n : ℝ) + 1 / 2 := min_eq_right hqR
      rw [hmax, hmin, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · have hmax : max (q : ℝ) ((n : ℝ) - 1 / 2) = (q : ℝ) := max_eq_left hqL
      have hmin : min (q : ℝ) ((n : ℝ) + 1 / 2) = (q : ℝ) := min_eq_left hqR
      rw [hmax, hmin, sub_self, abs_zero]
      exact abs_nonneg _

private theorem clamp_rat_mem_Icc (n : ℕ) (q : ℚ) :
    (n : ℚ) - 1 / 2 ≤ min (max q ((n : ℚ) - 1 / 2)) ((n : ℚ) + 1 / 2) ∧
      min (max q ((n : ℚ) - 1 / 2)) ((n : ℚ) + 1 / 2) ≤ (n : ℚ) + 1 / 2 :=
  ⟨le_min (le_max_right _ _) (by linarith), min_le_right _ _⟩

private theorem cauchyRep_haltingInterval_computablyTranslates_restrict_cauchyRepReal :
    ComputablyTranslates
      (MultiRepresentation.ofRepresentation haltingIntervalCMS.cauchyRep)
      ((MultiRepresentation.ofRepresentation cauchyRepReal).restrict haltingIntervalSet) := by
  let req : List ℕ → ℕ → ℕ := fun _ m ↦ m + 2
  let out : List ℕ → ℕ → ℕ := fun w m ↦ encodeRat (ratOfHaltingCode (w.getD (m + 1) 0))
  let F : (ℕ → ℕ) → (ℕ → ℕ) := fun p m ↦ encodeRat (ratOfHaltingCode (p (m + 1)))
  have hout_comp : Computable₂ out :=
    (Computable.encode.comp
      (computable_ratOfHaltingCode.comp
        ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst
          (Computable.succ.comp Computable.snd)))).to₂
  have hreq_comp : Computable₂ req :=
    Computable₂.mk <| (Computable.succ.comp (Computable.succ.comp Computable.snd)).of_eq
      fun _ ↦ rfl
  have hF : IsType2Computable (fun p : ℕ → ℕ ↦ Part.some (F p)) :=
    IsType2Computable.of_req_out hreq_comp hout_comp (fun _ _ _ _ _ ↦ rfl)
      (fun u v m huv hlen ↦ by
        dsimp only [out, req] at hlen ⊢
        have hmu : m + 1 < u.length := by omega
        have hmv : m + 1 < v.length := lt_of_lt_of_le hmu huv.length_le
        rw [list_getD_eq_getElem hmv 0, list_getD_eq_getElem hmu 0, huv.getElem hmu])
      (fun p m ↦ ⟨m + 2, le_rfl, by dsimp only [out, F]; rw [getD_prefixWord p (by omega) 0]⟩)
  refine computablyTranslates_iff_subset.mpr
    ⟨_, hF, fun p _ ↦ ⟨F p, Part.mem_some _, fun x hx ↦ ?_⟩⟩
  rw [MultiRepresentation.mem_ofRepresentation_iff] at hx
  rw [MultiRepresentation.mem_restrict_iff, MultiRepresentation.mem_ofRepresentation_iff]
  refine mem_cauchyRepReal_of_abs_sub_le fun m ↦ ?_
  have hdom := haltingIntervalCMS.mem_numbering_dom_of_mem_cauchyRep hx (m + 1)
  have hbound := haltingIntervalCMS.dist_pt_le_of_mem_cauchyRep hx (m + 1) hdom
  change |(haltingIntervalCMS.pt (p (m + 1)) hdom).1 - x.1| ≤ _ at hbound
  rw [haltingIntervalCMS_pt, abs_sub_comm] at hbound
  dsimp only [F]
  rw [ofNat_encodeRat]
  simpa [Nat.cast_add, Nat.cast_one] using hbound

private theorem restrict_cauchyRepReal_computablyTranslates_cauchyRep_haltingInterval :
    ComputablyTranslates
      ((MultiRepresentation.ofRepresentation cauchyRepReal).restrict haltingIntervalSet)
      (MultiRepresentation.ofRepresentation haltingIntervalCMS.cauchyRep) := by
  let clamp : ℕ → ℚ → ℚ := fun n q ↦ min (max q ((n : ℚ) - 1 / 2)) ((n : ℚ) + 1 / 2)
  have hclamp_comp : Computable₂ clamp :=
    Computable₂.mk <| computable_rat_min.comp
      (computable_rat_max.comp Computable.snd
        (computable_rat_sub.comp (computable_rat_ofNat.comp Computable.fst)
          (Computable.const (1 / 2 : ℚ))))
      (computable_rat_add.comp (computable_rat_ofNat.comp Computable.fst)
        (Computable.const (1 / 2 : ℚ)))
  let P : (List ℕ × ℕ) → ℕ → Bool := fun wm t ↦
    let q := Denumerable.ofNat ℚ (wm.1.getD (wm.2 + 3) 0)
    let n := t.unpair.1
    let s := t.unpair.2
    let tol := (2 : ℚ) ^ (-((wm.2 : ℤ) + 3))
    decide (|(n : ℚ) - q| ≤ tol) || (haltsAtStep n s && decide (|clamp n q - q| ≤ tol))
  have hP_comp : Computable₂ P := by
    have hq : Computable fun arg : (List ℕ × ℕ) × ℕ ↦
        Denumerable.ofNat ℚ (arg.1.1.getD (arg.1.2 + 3) 0) :=
      ((Computable.ofNat ℚ).comp
        ((Primrec.list_getD (0 : ℕ)).to_comp.comp
          (Computable.fst.comp Computable.fst)
          ((Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.fst)
            (Computable.const 3))))).of_eq fun _ ↦ rfl
    have hn : Computable fun arg : (List ℕ × ℕ) × ℕ ↦ arg.2.unpair.1 :=
      Computable.fst.comp (Computable.unpair.comp Computable.snd)
    have hs : Computable fun arg : (List ℕ × ℕ) × ℕ ↦ arg.2.unpair.2 :=
      Computable.snd.comp (Computable.unpair.comp Computable.snd)
    have htol : Computable fun arg : (List ℕ × ℕ) × ℕ ↦ (2 : ℚ) ^ (-((arg.1.2 : ℤ) + 3)) :=
      (computable_rat_zpow.comp (Computable.const (2 : ℚ))
        (computable_neg_add_three_int (Computable.snd.comp Computable.fst))).of_eq fun _ ↦ rfl
    have h1 : Computable fun arg : (List ℕ × ℕ) × ℕ ↦
        decide (|(arg.2.unpair.1 : ℚ) - Denumerable.ofNat ℚ (arg.1.1.getD (arg.1.2 + 3) 0)| ≤
          (2 : ℚ) ^ (-((arg.1.2 : ℤ) + 3))) :=
      (computable_decide_rat_le.comp
        ((computable_rat_abs.comp
          (computable_rat_sub.comp (computable_rat_ofNat.comp hn) hq)).pair htol)).of_eq
        fun _ ↦ rfl
    have h2 : Computable fun arg : (List ℕ × ℕ) × ℕ ↦
        decide (|clamp arg.2.unpair.1 (Denumerable.ofNat ℚ (arg.1.1.getD (arg.1.2 + 3) 0)) -
            Denumerable.ofNat ℚ (arg.1.1.getD (arg.1.2 + 3) 0)| ≤
          (2 : ℚ) ^ (-((arg.1.2 : ℤ) + 3))) :=
      (computable_decide_rat_le.comp
        ((computable_rat_abs.comp
          (computable_rat_sub.comp (hclamp_comp.comp hn hq) hq)).pair htol)).of_eq fun _ ↦ rfl
    have hhalt : Computable fun arg : (List ℕ × ℕ) × ℕ ↦
        haltsAtStep arg.2.unpair.1 arg.2.unpair.2 :=
      (primrec₂_haltsAtStep.to_comp.comp hn hs).of_eq fun _ ↦ rfl
    exact Computable₂.mk <| (Primrec.or.to_comp.comp h1
      (Primrec.and.to_comp.comp hhalt h2)).of_eq fun _ ↦ rfl
  let outCode : ℚ → ℕ → ℕ → ℕ := fun q m t ↦
    let n := t.unpair.1
    let s := t.unpair.2
    bif decide (|(n : ℚ) - q| ≤ (2 : ℚ) ^ (-((m : ℤ) + 3))) then haltingCodeNat n
    else Nat.pair n (Nat.pair (encodeRat (clamp n q)) s)
  have houtCode_comp : Computable fun arg : (ℚ × ℕ) × ℕ ↦
      outCode arg.1.1 arg.1.2 arg.2 := by
    have hq : Computable fun arg : (ℚ × ℕ) × ℕ ↦ arg.1.1 := Computable.fst.comp Computable.fst
    have hm : Computable fun arg : (ℚ × ℕ) × ℕ ↦ arg.1.2 := Computable.snd.comp Computable.fst
    have hn : Computable fun arg : (ℚ × ℕ) × ℕ ↦ arg.2.unpair.1 :=
      Computable.fst.comp (Computable.unpair.comp Computable.snd)
    have hs : Computable fun arg : (ℚ × ℕ) × ℕ ↦ arg.2.unpair.2 :=
      Computable.snd.comp (Computable.unpair.comp Computable.snd)
    have htol : Computable fun arg : (ℚ × ℕ) × ℕ ↦ (2 : ℚ) ^ (-((arg.1.2 : ℤ) + 3)) :=
      (computable_rat_zpow.comp (Computable.const (2 : ℚ))
        (computable_neg_add_three_int hm)).of_eq fun _ ↦ rfl
    have hcond : Computable fun arg : (ℚ × ℕ) × ℕ ↦
        decide (|(arg.2.unpair.1 : ℚ) - arg.1.1| ≤ (2 : ℚ) ^ (-((arg.1.2 : ℤ) + 3))) :=
      (computable_decide_rat_le.comp
        ((computable_rat_abs.comp
          (computable_rat_sub.comp (computable_rat_ofNat.comp hn) hq)).pair htol)).of_eq
        fun _ ↦ rfl
    have hbr1 : Computable fun arg : (ℚ × ℕ) × ℕ ↦ haltingCodeNat arg.2.unpair.1 :=
      (computable_haltingCodeNat.comp hn).of_eq fun _ ↦ rfl
    have hbr2 : Computable fun arg : (ℚ × ℕ) × ℕ ↦
        Nat.pair arg.2.unpair.1 (Nat.pair (encodeRat (clamp arg.2.unpair.1 arg.1.1))
          arg.2.unpair.2) :=
      (Primrec₂.natPair.to_comp.comp hn
        (Primrec₂.natPair.to_comp.comp
          (Computable.encode.comp (hclamp_comp.comp hn hq)) hs)).of_eq fun _ ↦ rfl
    exact (Computable.cond hcond hbr1 hbr2).of_eq fun _ ↦ rfl
  let step : List ℕ → ℕ → Option ℕ := fun w m ↦
    if m + 3 < w.length then
      (firstNat? (P (w, m)) w.length).map fun t ↦
        outCode (Denumerable.ofNat ℚ (w.getD (m + 3) 0)) m t
    else none
  have hcomp_step : Computable₂ step := by
    have hlen_lt : Computable fun wm : List ℕ × ℕ ↦ decide (wm.2 + 3 < wm.1.length) :=
      Primrec.nat_lt.decide.to_comp.comp
        (Primrec.nat_add.to_comp.comp Computable.snd (Computable.const 3))
        (Computable.list_length.comp Computable.fst)
    have hfn : Computable fun wm : List ℕ × ℕ ↦ firstNat? (P wm) wm.1.length :=
      ((computable_firstNat? hP_comp).comp
        (Computable.id.pair (Computable.list_length.comp Computable.fst))).of_eq fun _ ↦ rfl
    have hq_w : Computable fun wm : List ℕ × ℕ ↦
        Denumerable.ofNat ℚ (wm.1.getD (wm.2 + 3) 0) :=
      (Computable.ofNat ℚ).comp
        ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst
          (Primrec.nat_add.to_comp.comp Computable.snd (Computable.const 3)))
    have hmap : Computable₂ fun (wm : List ℕ × ℕ) (t : ℕ) ↦
        outCode (Denumerable.ofNat ℚ (wm.1.getD (wm.2 + 3) 0)) wm.2 t :=
      (houtCode_comp.comp
        (((hq_w.comp Computable.fst).pair (Computable.snd.comp Computable.fst)).pair
          Computable.snd)).to₂
    exact Computable₂.mk <| (Computable.cond hlen_lt (Computable.option_map hfn hmap)
      (Computable.const none)).of_eq fun ⟨w, m⟩ ↦ by
        dsimp only [step]
        split_ifs with h <;> simp [h]
  have hcons_step : IsPrefixConsistent step := by
    rw [isPrefixConsistent_iff]
    intro u v huv m b hb
    dsimp only [step] at hb ⊢
    split_ifs at hb with hlen
    · have hlen_v : m + 3 < v.length := lt_of_lt_of_le hlen huv.length_le
      obtain ⟨t, ht_fn, rfl⟩ := Option.map_eq_some_iff.mp hb
      have hget : v.getD (m + 3) 0 = u.getD (m + 3) 0 := by
        rw [list_getD_eq_getElem hlen_v 0, list_getD_eq_getElem hlen 0, huv.getElem hlen]
      have hPQ : ∀ i < u.length, P (v, m) i = P (u, m) i := fun i _ ↦ by
        dsimp only [P]; rw [hget]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlen_v h),
        firstNat?_mono huv.length_le hPQ ht_fn, Option.map_some, hget]
  refine computablyTranslates_iff_subset.mpr ⟨evalWordMachine (wordMachineOfStep step),
    isType2Computable_iff.mpr ⟨wordMachineOfStep step, computable_wordMachineOfStep hcomp_step,
      hcons_step.isPrefixMonotone_wordMachineOfStep, rfl⟩, fun p hp ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ :=
    ((MultiRepresentation.ofRepresentation cauchyRepReal).restrict
      haltingIntervalSet).mem_dom_iff.mp hp
  rw [MultiRepresentation.mem_restrict_iff, MultiRepresentation.mem_ofRepresentation_iff] at hx₀
  have hstep_ex : ∀ m : ℕ, ∃ N : ℕ, ∃ c : ℕ, step (prefixWord p N) m = some c := by
    intro m
    let q := Denumerable.ofNat ℚ (p (m + 3))
    have hq_err := abs_sub_ofNat_le_of_mem_cauchyRepReal hx₀ (m + 3)
    have htol_cast : ((((2 : ℚ) ^ (-((m : ℤ) + 3)) : ℚ) : ℝ)) = (2 : ℝ) ^ (-((m + 3 : ℕ) : ℤ)) :=
      by rw [Rat.cast_zpow, Rat.cast_ofNat]; push_cast; rfl
    rcases mem_haltingIntervalSet_iff.mp x₀.2 with ⟨n, hnK, hnL, hnR⟩ | ⟨n, _, hxn⟩
    · obtain ⟨s, hs⟩ := exists_haltsAtStep_of_mem_diagonalHaltingSet hnK
      let t := Nat.pair n s
      let N := max (m + 4) (t + 1)
      have hmN : m + 3 < N := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
      have htN : t < N := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
      have hclamp_err : |((clamp n q : ℚ) : ℝ) - (q : ℝ)| ≤ (2 : ℝ) ^ (-((m + 3 : ℕ) : ℤ)) :=
        (clamp_rat_sub_le_abs hnL hnR).trans hq_err
      have hclamp_rat : |clamp n q - q| ≤ (2 : ℚ) ^ (-((m : ℤ) + 3)) := by
        rw [← Rat.cast_le (K := ℝ), Rat.cast_abs, Rat.cast_sub, htol_cast]
        exact hclamp_err
      have hPt : P (prefixWord p N, m) t = true := by
        dsimp only [P, t]
        rw [getD_prefixWord p hmN 0, Nat.unpair_pair]
        dsimp only
        rw [hs, decide_eq_true hclamp_rat, Bool.true_and, Bool.or_true]
      obtain ⟨t', _, ht'_fn, _⟩ := exists_firstNat?_of_pos (n := (prefixWord p N).length)
        (by rw [length_prefixWord]; exact htN) hPt
      refine ⟨N, outCode (Denumerable.ofNat ℚ ((prefixWord p N).getD (m + 3) 0)) m t', ?_⟩
      dsimp only [step]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by rw [length_prefixWord]; exact hmN) h), ht'_fn,
        Option.map_some]
    · let t := Nat.pair n 0
      let N := max (m + 4) (t + 1)
      have hmN : m + 3 < N := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
      have htN : t < N := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
      have hn_rat : |(n : ℚ) - q| ≤ (2 : ℚ) ^ (-((m : ℤ) + 3)) := by
        rw [← Rat.cast_le (K := ℝ), Rat.cast_abs, Rat.cast_sub, Rat.cast_natCast, htol_cast,
          ← hxn]
        exact hq_err
      have hPt : P (prefixWord p N, m) t = true := by
        dsimp only [P, t]
        rw [getD_prefixWord p hmN 0, Nat.unpair_pair]
        dsimp only
        rw [decide_eq_true hn_rat, Bool.true_or]
      obtain ⟨t', _, ht'_fn, _⟩ := exists_firstNat?_of_pos (n := (prefixWord p N).length)
        (by rw [length_prefixWord]; exact htN) hPt
      refine ⟨N, outCode (Denumerable.ofNat ℚ ((prefixWord p N).getD (m + 3) 0)) m t', ?_⟩
      dsimp only [step]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by rw [length_prefixWord]; exact hmN) h), ht'_fn,
        Option.map_some]
  let g : ℕ → ℕ := fun m ↦ (hstep_ex m).choose_spec.choose
  have hg_step : ∀ m : ℕ, ∃ N : ℕ, step (prefixWord p N) m = some (g m) :=
    fun m ↦ ⟨(hstep_ex m).choose, (hstep_ex m).choose_spec.choose_spec⟩
  have hg_mem : g ∈ evalWordMachine (wordMachineOfStep step) p :=
    hcons_step.mem_evalWordMachine_wordMachineOfStep_iff.mpr hg_step
  refine ⟨g, hg_mem, fun x hx ↦ ?_⟩
  rw [MultiRepresentation.mem_restrict_iff, MultiRepresentation.mem_ofRepresentation_iff] at hx
  rw [MultiRepresentation.mem_ofRepresentation_iff, ComputableMetricSpace.mem_cauchyRep_iff]
  have herr_g : ∀ m : ℕ,
      dist (haltingIntervalCMS.pt (g m) (haltingIntervalCMS_dom (g m))) x ≤
        (2 : ℝ) ^ (-((m : ℤ) + 2)) := fun m ↦ by
    obtain ⟨N, hN⟩ := hg_step m
    dsimp only [step] at hN
    split_ifs at hN with hmN
    rw [length_prefixWord] at hmN
    obtain ⟨t, ht_fn, hgm⟩ := Option.map_eq_some_iff.mp hN
    have hPt := (firstNat?_eq_some_spec ht_fn).2
    rw [getD_prefixWord p hmN 0] at hgm
    let q := Denumerable.ofNat ℚ (p (m + 3))
    have hq_err := abs_sub_ofNat_le_of_mem_cauchyRepReal hx (m + 3)
    have htol_cast : ((((2 : ℚ) ^ (-((m : ℤ) + 3)) : ℚ) : ℝ)) = (2 : ℝ) ^ (-((m + 3 : ℕ) : ℤ)) :=
      by rw [Rat.cast_zpow, Rat.cast_ofNat]; push_cast; rfl
    have hsum : (2 : ℝ) ^ (-((m + 3 : ℕ) : ℤ)) + (2 : ℝ) ^ (-((m + 3 : ℕ) : ℤ)) =
        (2 : ℝ) ^ (-((m : ℤ) + 2)) := by
      have hz : (-((m : ℤ) + 2)) = (-((m + 3 : ℕ) : ℤ)) + 1 := by omega
      rw [hz, zpow_add₀ (by norm_num), zpow_one, mul_two]
    change |(haltingIntervalCMS.pt (g m) (haltingIntervalCMS_dom (g m))).1 - x.1| ≤ _
    rw [haltingIntervalCMS_pt, ← hgm]
    dsimp only [outCode]
    dsimp only [P] at hPt
    rw [getD_prefixWord p hmN 0] at hPt
    change |((ratOfHaltingCode (bif decide (|(t.unpair.1 : ℚ) - q| ≤ (2 : ℚ) ^ (-((m : ℤ) + 3)))
      then haltingCodeNat t.unpair.1
      else Nat.pair t.unpair.1 (Nat.pair (encodeRat (clamp t.unpair.1 q)) t.unpair.2)) : ℚ) :
        ℝ) - x.1| ≤ (2 : ℝ) ^ (-((m : ℤ) + 2))
    change (decide (|(t.unpair.1 : ℚ) - q| ≤ (2 : ℚ) ^ (-((m : ℤ) + 3))) ||
      (haltsAtStep t.unpair.1 t.unpair.2 &&
        decide (|clamp t.unpair.1 q - q| ≤ (2 : ℚ) ^ (-((m : ℤ) + 3))))) = true at hPt
    by_cases hnat : |(t.unpair.1 : ℚ) - q| ≤ (2 : ℚ) ^ (-((m : ℤ) + 3))
    · rw [decide_eq_true hnat, Bool.cond_true, ratOfHaltingCode_haltingCodeNat, Rat.cast_natCast]
      have hnatR : |(t.unpair.1 : ℝ) - (q : ℝ)| ≤ (2 : ℝ) ^ (-((m + 3 : ℕ) : ℤ)) := by
        have h := Rat.cast_le (K := ℝ).mpr hnat
        rwa [Rat.cast_abs, Rat.cast_sub, Rat.cast_natCast, htol_cast] at h
      exact ((abs_sub_le _ (q : ℝ) _).trans (add_le_add hnatR (by rwa [abs_sub_comm]))).trans_eq
        hsum
    · rw [decide_eq_false hnat, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hPt
      have hlo : (t.unpair.1 : ℚ) - 1 / 2 ≤ clamp t.unpair.1 q :=
        (clamp_rat_mem_Icc t.unpair.1 q).1
      have hhi : clamp t.unpair.1 q ≤ (t.unpair.1 : ℚ) + 1 / 2 :=
        (clamp_rat_mem_Icc t.unpair.1 q).2
      have hrat_eq : ratOfHaltingCode (Nat.pair t.unpair.1
          (Nat.pair (encodeRat (clamp t.unpair.1 q)) t.unpair.2)) = clamp t.unpair.1 q := by
        dsimp only [ratOfHaltingCode]
        rw [Nat.unpair_pair, Nat.unpair_pair, ofNat_encodeRat,
          decide_eq_true hlo, decide_eq_true hhi, hPt.1]
        rfl
      rw [decide_eq_false hnat, Bool.cond_false, hrat_eq]
      have hclampR :
          |((clamp t.unpair.1 q : ℚ) : ℝ) - (q : ℝ)| ≤ (2 : ℝ) ^ (-((m + 3 : ℕ) : ℤ)) := by
        have h := Rat.cast_le (K := ℝ).mpr hPt.2
        rwa [Rat.cast_abs, Rat.cast_sub, htol_cast] at h
      exact ((abs_sub_le _ (q : ℝ) _).trans (add_le_add hclampR (by rwa [abs_sub_comm]))).trans_eq
        hsum
  refine ⟨fun k ↦ haltingIntervalCMS_dom (g k), fun i j hij ↦ ?_, ?_⟩
  · have hle : (2 : ℝ) ^ (-((i : ℤ) + 2)) ≤ (2 : ℝ) ^ (-((j : ℤ) + 2)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hsum :
        (2 : ℝ) ^ (-((j : ℤ) + 2)) + (2 : ℝ) ^ (-((j : ℤ) + 2)) < (2 : ℝ) ^ (-(j : ℤ)) := by
      have hz : (-((j : ℤ) + 2)) = (-(j : ℤ)) + (-2 : ℤ) := by omega
      rw [hz, zpow_add₀ (by norm_num)]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(j : ℤ)) := zpow_pos (by positivity) _
      rw [show (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 by norm_num]
      linarith
    calc
      dist (haltingIntervalCMS.pt (g i) (haltingIntervalCMS_dom (g i)))
          (haltingIntervalCMS.pt (g j) (haltingIntervalCMS_dom (g j)))
          ≤ dist (haltingIntervalCMS.pt (g i) (haltingIntervalCMS_dom (g i))) x +
              dist x (haltingIntervalCMS.pt (g j) (haltingIntervalCMS_dom (g j))) :=
            dist_triangle _ x _
      _ = dist (haltingIntervalCMS.pt (g i) (haltingIntervalCMS_dom (g i))) x +
            dist (haltingIntervalCMS.pt (g j) (haltingIntervalCMS_dom (g j))) x := by
            rw [dist_comm x]
      _ ≤ (2 : ℝ) ^ (-((i : ℤ) + 2)) + (2 : ℝ) ^ (-((j : ℤ) + 2)) :=
            add_le_add (herr_g i) (herr_g j)
      _ ≤ (2 : ℝ) ^ (-((j : ℤ) + 2)) + (2 : ℝ) ^ (-((j : ℤ) + 2)) := add_le_add hle le_rfl
      _ < (2 : ℝ) ^ (-(j : ℤ)) := hsum
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_two_pow_neg_lt hε
    refine ⟨N, fun k hk ↦ ?_⟩
    have hle : (2 : ℝ) ^ (-((k : ℤ) + 2)) ≤ (2 : ℝ) ^ (-(N : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact (herr_g k).trans_lt (hle.trans_lt hN)

/-- `haltingIntervalCMS.cauchyRep` is computably equivalent to `cauchyRepReal.restrict`. -/
theorem cauchyRep_haltingInterval_computablyEquiv_restrict_cauchyRepReal :
    ComputablyEquiv
      (MultiRepresentation.ofRepresentation haltingIntervalCMS.cauchyRep)
      ((MultiRepresentation.ofRepresentation cauchyRepReal).restrict haltingIntervalSet) :=
  computablyEquiv_iff.mpr
    ⟨cauchyRep_haltingInterval_computablyTranslates_restrict_cauchyRepReal,
      restrict_cauchyRepReal_computablyTranslates_cauchyRep_haltingInterval⟩

/-- Computable translation passes to subspace restrictions `ρ.restrict A`. -/
theorem ComputablyTranslates.restrict {X : Type*} {ρ₁ ρ₂ : MultiRepresentation X}
    (h : ComputablyTranslates ρ₁ ρ₂) (A : Set X) :
    ComputablyTranslates (ρ₁.restrict A) (ρ₂.restrict A) := by
  obtain ⟨F, hF, hsub⟩ := computablyTranslates_iff_subset.mp h
  refine computablyTranslates_iff_subset.mpr ⟨F, hF, fun f hf ↦ ?_⟩
  obtain ⟨a₀, ha₀⟩ := (ρ₁.restrict A).mem_dom_iff.mp hf
  rw [MultiRepresentation.mem_restrict_iff] at ha₀
  obtain ⟨g, hgf, hsub_f⟩ := hsub f (ρ₁.mem_dom_iff.mpr ⟨a₀.1, ha₀⟩)
  exact ⟨g, hgf, fun a ha ↦ (MultiRepresentation.mem_restrict_iff _ _).mpr
    (hsub_f ((MultiRepresentation.mem_restrict_iff _ _).mp ha))⟩

/-- Computable equivalence passes to subspace restrictions `ρ.restrict A`. -/
theorem ComputablyEquiv.restrict {X : Type*} {ρ₁ ρ₂ : MultiRepresentation X}
    (h : ComputablyEquiv ρ₁ ρ₂) (A : Set X) :
    ComputablyEquiv (ρ₁.restrict A) (ρ₂.restrict A) :=
  computablyEquiv_iff.mpr
    ⟨(computablyEquiv_iff.mp h).1.restrict A, (computablyEquiv_iff.mp h).2.restrict A⟩

/-- `haltingIntervalCMS.cauchyRep` is computably equivalent to
`(gammaSubbasis.rhoMin _).restrict haltingIntervalSet`. -/
theorem cauchyRep_haltingInterval_computablyEquiv_restrict_rhoMin_gammaSubbasis :
    ComputablyEquiv
      (MultiRepresentation.ofRepresentation haltingIntervalCMS.cauchyRep)
      ((gammaSubbasis.rhoMin coversUniv_gammaSubbasis).restrict haltingIntervalSet) :=
  cauchyRep_haltingInterval_computablyEquiv_restrict_cauchyRepReal.trans
    (rhoMin_gammaSubbasis_computablyEquiv_cauchyRepReal.symm.restrict haltingIntervalSet)

/-! ## Proposition 5.3: Strictness of `ρ_Cau ≤ ρ^min` even for effectively separable spaces -/

private theorem not_computablyTranslates_rhoMin_haltingInterval_cauchyRep_of_seq
    (S : NumberedSubbasis haltingIntervalSet) (hcov : S.CoversUniv)
    (m : ℕ → ℕ) (hm_comp : Computable m) (hm_dom : ∀ n : ℕ, m n ∈ S.dom)
    (hm_set : ∀ n : ℕ,
      S.setAt (m n) (hm_dom n) =
        {x : haltingIntervalSet | x.1 ∈ Set.Ioo ((n : ℝ) - 1 / 4) ((n : ℝ) + 1 / 4)}) :
    ¬ ComputablyTranslates (S.rhoMin hcov)
      (MultiRepresentation.ofRepresentation haltingIntervalCMS.cauchyRep) := by
  intro htrans
  obtain ⟨F, hF_comp, hsub⟩ := computablyTranslates_iff_subset.mp htrans
  obtain ⟨φ, hφ_comp, hφ_mono, rfl⟩ := isType2Computable_iff.mp hF_comp
  let P : ℕ → Prop := fun n ↦ ∃ k : ℕ, 3 < (φ (prefixWord (fun _ ↦ m n) k)).length
  have hpref_comp : Computable fun nk : ℕ × ℕ ↦ prefixWord (fun _ ↦ m nk.1) nk.2 :=
    (Computable.list_map (Primrec.list_range.to_comp.comp Computable.snd)
      (hm_comp.comp (Computable.fst.comp Computable.fst)).to₂).of_eq fun ⟨n, k⟩ ↦
      List.ext_getElem (by simp) fun i _ _ ↦ by simp
  have hdec : ComputablePred fun nk : ℕ × ℕ ↦
      3 < (φ (prefixWord (fun _ ↦ m nk.1) nk.2)).length :=
    Computable.computablePred
      (Primrec.nat_lt.decide.to_comp.comp (Computable.const 3)
        (Computable.list_length.comp (hφ_comp.comp hpref_comp)))
  have hP_re : REPred P := ComputablePred.rePred_exists hdec
  have hP_iff : ∀ n : ℕ, P n ↔ n ∉ Nat.Partrec.diagonalHaltingSet := fun n ↦ by
    refine ⟨fun ⟨k, hk⟩ hnK ↦ ?_, fun hnK ↦ ?_⟩
    · have hx₁_mem : (n : ℝ) - 3 / 16 ∈ haltingIntervalSet :=
        mem_haltingIntervalSet_iff.mpr (Or.inl ⟨n, hnK, by linarith, by linarith⟩)
      have hx₂_mem : (n : ℝ) + 3 / 16 ∈ haltingIntervalSet :=
        mem_haltingIntervalSet_iff.mpr (Or.inl ⟨n, hnK, by linarith, by linarith⟩)
      let x₁ : haltingIntervalSet := ⟨(n : ℝ) - 3 / 16, hx₁_mem⟩
      let x₂ : haltingIntervalSet := ⟨(n : ℝ) + 3 / 16, hx₂_mem⟩
      have hx₁_set : x₁ ∈ S.setAt (m n) (hm_dom n) := by
        rw [hm_set n]; exact ⟨by dsimp [x₁]; linarith, by dsimp [x₁]; linarith⟩
      have hx₂_set : x₂ ∈ S.setAt (m n) (hm_dom n) := by
        rw [hm_set n]; exact ⟨by dsimp [x₂]; linarith, by dsimp [x₂]; linarith⟩
      obtain ⟨g₁, hg₁⟩ := (S.rhoMin hcov).exists_mem x₁
      obtain ⟨g₂, hg₂⟩ := (S.rhoMin hcov).exists_mem x₂
      let f₁ : ℕ → ℕ := PiNat.prependWord (prefixWord (fun _ ↦ m n) k) g₁
      let f₂ : ℕ → ℕ := PiNat.prependWord (prefixWord (fun _ ↦ m n) k) g₂
      have hmk_name : ∀ (x : haltingIntervalSet) (g : ℕ → ℕ),
          x ∈ S.setAt (m n) (hm_dom n) → x ∈ S.rhoMin hcov g →
          x ∈ S.rhoMin hcov (PiNat.prependWord (prefixWord (fun _ ↦ m n) k) g) := by
        intro x g hx_mn hg
        obtain ⟨hg_all, hg_sub⟩ := (S.mem_rhoMin_iff hcov).mp hg
        rw [S.mem_rhoMin_iff hcov]
        refine ⟨fun i ↦ ?_, fun U hU hxU ↦ ?_⟩
        · by_cases hi : i < k
          · have hfi : PiNat.prependWord (prefixWord (fun _ ↦ m n) k) g i = m n :=
              prependWord_prefixWord_lt _ _ hi
            have hi_dom : PiNat.prependWord (prefixWord (fun _ ↦ m n) k) g i ∈ S.dom := by
              rw [hfi]
              exact hm_dom n
            refine ⟨hi_dom, ?_⟩
            rw [setAt_eq_of_eq S hfi hi_dom (hm_dom n)]
            exact hx_mn
          · have hfi : PiNat.prependWord (prefixWord (fun _ ↦ m n) k) g i = g (i - k) := by
              have h := prependWord_prefixWord_add (fun _ ↦ m n) g k (i - k)
              rwa [Nat.add_sub_of_le (not_lt.mp hi)] at h
            exact ⟨hfi ▸ (hg_all (i - k)).choose,
              setAt_eq_of_eq S hfi _ _ ▸ (hg_all (i - k)).choose_spec⟩
        · obtain ⟨L₀, hL₀, hsub₀⟩ := hg_sub U hU hxU
          let L : List ℕ := L₀.map (fun i ↦ k + i)
          have hL : ∀ j ∈ L,
              PiNat.prependWord (prefixWord (fun _ ↦ m n) k) g j ∈ S.dom := fun j hj ↦ by
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
            rw [prependWord_prefixWord_add]
            exact hL₀ i hi
          refine ⟨L, hL, fun y hy ↦ hsub₀ (Set.mem_iInter.mpr fun ⟨i, hi⟩ ↦ ?_)⟩
          have hyi := Set.mem_iInter.mp hy ⟨k + i, List.mem_map_of_mem hi⟩
          rwa [setAt_eq_of_eq S (prependWord_prefixWord_add _ g k i) _ (hL₀ i hi)] at hyi
      have hxf₁ : x₁ ∈ S.rhoMin hcov f₁ := hmk_name x₁ g₁ hx₁_set hg₁
      have hxf₂ : x₂ ∈ S.rhoMin hcov f₂ := hmk_name x₂ g₂ hx₂_set hg₂
      obtain ⟨q₁, hq₁_eval, hsub₁⟩ := hsub f₁ ((S.rhoMin hcov).mem_dom_iff.mpr ⟨x₁, hxf₁⟩)
      obtain ⟨q₂, hq₂_eval, hsub₂⟩ := hsub f₂ ((S.rhoMin hcov).mem_dom_iff.mpr ⟨x₂, hxf₂⟩)
      have hpfx₁ : prefixWord f₁ k = prefixWord (fun _ ↦ m n) k :=
        List.ext_getElem (by simp) fun i hi _ ↦ by
          rw [length_prefixWord] at hi
          dsimp only [f₁]
          rw [getElem_prefixWord, getElem_prefixWord, prependWord_prefixWord_lt _ _ hi]
      have hpfx₂ : prefixWord f₂ k = prefixWord (fun _ ↦ m n) k :=
        List.ext_getElem (by simp) fun i hi _ ↦ by
          rw [length_prefixWord] at hi
          dsimp only [f₂]
          rw [getElem_prefixWord, getElem_prefixWord, prependWord_prefixWord_lt _ _ hi]
      have hcyl₁ := (hφ_mono.mem_evalWordMachine_iff.mp hq₁_eval).2 k
      have hcyl₂ := (hφ_mono.mem_evalWordMachine_iff.mp hq₂_eval).2 k
      rw [hpfx₁] at hcyl₁
      rw [hpfx₂] at hcyl₂
      have hq3 : q₁ 3 = q₂ 3 :=
        (PiNat.mem_wordCylinder_iff.mp hcyl₁ 3 hk).trans
          (PiNat.mem_wordCylinder_iff.mp hcyl₂ 3 hk).symm
      have hx₁_cau : x₁ ∈ haltingIntervalCMS.cauchyRep q₁ :=
        (MultiRepresentation.mem_ofRepresentation_iff _).mp (hsub₁ hxf₁)
      have hx₂_cau : x₂ ∈ haltingIntervalCMS.cauchyRep q₂ :=
        (MultiRepresentation.mem_ofRepresentation_iff _).mp (hsub₂ hxf₂)
      have hd₁ := haltingIntervalCMS.mem_numbering_dom_of_mem_cauchyRep hx₁_cau 3
      have hd₂ := haltingIntervalCMS.mem_numbering_dom_of_mem_cauchyRep hx₂_cau 3
      have hpt₁ := haltingIntervalCMS.dist_pt_le_of_mem_cauchyRep hx₁_cau 3 hd₁
      have hpt₂ := haltingIntervalCMS.dist_pt_le_of_mem_cauchyRep hx₂_cau 3 hd₂
      have hpt_eq : haltingIntervalCMS.pt (q₁ 3) hd₁ = haltingIntervalCMS.pt (q₂ 3) hd₂ := by
        apply Subtype.ext
        rw [haltingIntervalCMS_pt, haltingIntervalCMS_pt, hq3]
      have htri := dist_triangle x₁ (haltingIntervalCMS.pt (q₁ 3) hd₁) x₂
      rw [hpt_eq] at htri hpt₁
      rw [dist_comm (haltingIntervalCMS.pt (q₂ 3) hd₂) x₁] at hpt₁
      have h23 : (2 : ℝ) ^ (-((3 : ℕ) : ℤ)) = 1 / 8 := by norm_num
      rw [h23] at hpt₁ hpt₂
      have hdist_x : dist x₁ x₂ = 3 / 8 := by
        change |((n : ℝ) - 3 / 16) - ((n : ℝ) + 3 / 16)| = 3 / 8
        rw [show ((n : ℝ) - 3 / 16) - ((n : ℝ) + 3 / 16) = -(3 / 8) by ring]
        norm_num
      linarith
    · let f : ℕ → ℕ := fun _ ↦ m n
      let x₀ : haltingIntervalSet := ⟨(n : ℝ), natCast_mem_haltingIntervalSet n⟩
      have hxf : x₀ ∈ S.rhoMin hcov f := by
        rw [S.mem_rhoMin_iff hcov]
        refine ⟨fun _ ↦ ⟨hm_dom n, ?_⟩, fun U hU hxU ↦ ?_⟩
        · rw [hm_set n]; exact ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
        · refine ⟨[0], fun i hi ↦ List.mem_singleton.mp hi ▸ hm_dom n, fun y hy ↦ ?_⟩
          have hy₀ := Set.mem_iInter.mp hy ⟨0, List.mem_singleton_self 0⟩
          have hy_set : y ∈ S.setAt (m n) (hm_dom n) := by simpa [f] using hy₀
          rw [hm_set n] at hy_set
          have hy_half : y.1 ∈ Set.Ioo ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) :=
            ⟨by linarith [hy_set.1], by linarith [hy_set.2]⟩
          have hy_eq : y.1 = (n : ℝ) := by
            rcases (mem_haltingIntervalSet_Ioo_half_iff hy_half).mp y.2 with hnK' | hyn
            · exact absurd hnK' hnK
            · exact hyn
          have : y = x₀ := Subtype.ext hy_eq
          exact this ▸ hxU
      obtain ⟨q, hq_eval, _⟩ := hsub f ((S.rhoMin hcov).mem_dom_iff.mpr ⟨x₀, hxf⟩)
      exact (hφ_mono.mem_evalWordMachine_iff.mp hq_eval).1 3
  have hnot_re : REPred (fun n ↦ n ∉ Nat.Partrec.diagonalHaltingSet) :=
    REPred.of_eq hP_re fun n ↦ hP_iff n
  exact Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.not_rePred_not hnot_re

/-- **Proposition 5.3 (`gammaSubbasis.restrict`)**: On `haltingIntervalSet`, the subbasis minimal
representation `(gammaSubbasis.restrict haltingIntervalSet).rhoMin` does not computably translate
to `haltingIntervalCMS.cauchyRep`. -/
theorem not_computablyTranslates_restrict_rhoMin_gammaSubbasis_haltingInterval_cauchyRep :
    ¬ ComputablyTranslates
        ((gammaSubbasis.restrict haltingIntervalSet).rhoMin
          (coversUniv_gammaSubbasis.restrict haltingIntervalSet))
        (MultiRepresentation.ofRepresentation haltingIntervalCMS.cauchyRep) := by
  let m : ℕ → ℕ := fun n ↦ Nat.pair (encodeRat ((n : ℚ) - 1 / 4)) (encodeRat ((n : ℚ) + 1 / 4))
  have hm_comp : Computable m :=
    Primrec₂.natPair.to_comp.comp
      (Computable.encode.comp (computable_rat_sub.comp computable_rat_ofNat
        (Computable.const (1 / 4 : ℚ))))
      (Computable.encode.comp (computable_rat_add.comp computable_rat_ofNat
        (Computable.const (1 / 4 : ℚ))))
  have hm_dom : ∀ n : ℕ, m n ∈ (gammaSubbasis.restrict haltingIntervalSet).dom := fun n ↦ by
    rw [gammaSubbasis.dom_restrict, pair_mem_dom_gammaSubbasis_iff,
      ofNat_encodeRat, ofNat_encodeRat]
    linarith
  refine not_computablyTranslates_rhoMin_haltingInterval_cauchyRep_of_seq _ _ m hm_comp hm_dom
    fun n ↦ ?_
  rw [gammaSubbasis.setAt_restrict, setAt_gammaSubbasis]
  ext x
  simp only [m, Nat.unpair_pair, ofNat_encodeRat, Rat.cast_sub, Rat.cast_natCast, Rat.cast_div,
    Rat.cast_one, Rat.cast_ofNat, Rat.cast_add, Set.mem_preimage, Set.mem_Ioo, Set.mem_ofPred_eq]

/-- **Proposition 5.3 (`ballNumbering.rhoMin`)**: On the effectively separable computable metric
space `haltingIntervalCMS`, `haltingIntervalCMS.ballNumbering.rhoMin` does not computably
translate to `haltingIntervalCMS.cauchyRep`. -/
theorem not_computablyTranslates_rhoMin_ballNumbering_haltingInterval_cauchyRep :
    ¬ ComputablyTranslates
        (haltingIntervalCMS.ballNumbering.rhoMin haltingIntervalCMS.coversUniv_ballNumbering)
        (MultiRepresentation.ofRepresentation haltingIntervalCMS.cauchyRep) := by
  let m : ℕ → ℕ := fun n ↦ Nat.pair (haltingCodeNat n) (encodeRat (1 / 4))
  have hm_comp : Computable m :=
    Primrec₂.natPair.to_comp.comp computable_haltingCodeNat (Computable.const (encodeRat (1 / 4)))
  have hm_dom : ∀ n : ℕ, m n ∈ haltingIntervalCMS.ballNumbering.dom := fun n ↦ by
    rw [haltingIntervalCMS.pair_mem_dom_ballNumbering_iff, ofNat_encodeRat]
    exact ⟨haltingIntervalCMS_dom _, by norm_num⟩
  refine not_computablyTranslates_rhoMin_haltingInterval_cauchyRep_of_seq _ _ m hm_comp hm_dom
    fun n ↦ ?_
  rw [haltingIntervalCMS.setAt_ballNumbering_pair (hm_dom n)]
  ext x
  simp only [Metric.mem_ball, ofNat_encodeRat, Set.mem_ofPred_eq, Set.mem_Ioo]
  change |x.1 - (haltingIntervalCMS.pt (haltingCodeNat n) _).1| < _ ↔ _
  rw [haltingIntervalCMS_pt, ratOfHaltingCode_haltingCodeNat, Rat.cast_natCast]
  simp only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, abs_sub_lt_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Universal negation of `M.ballNumbering.rhoMin ≤ M.cauchyRep`, even restricted to effectively
separable computable metric spaces. -/
theorem not_computablyTranslates_rhoMin_cauchyRep_general :
    ¬ ∀ (X : Type) [MetricSpace X] (M : ComputableMetricSpace X),
        M.IsEffectivelySeparable →
          ComputablyTranslates (M.ballNumbering.rhoMin M.coversUniv_ballNumbering)
            (MultiRepresentation.ofRepresentation M.cauchyRep) :=
  fun h ↦ not_computablyTranslates_rhoMin_ballNumbering_haltingInterval_cauchyRep
    (h haltingIntervalSet haltingIntervalCMS isEffectivelySeparable_haltingIntervalCMS)

/-! ## Proposition 4.4 and Corollary 4.5: Non-computable subspace embeddings for `ρ^min` -/

/-- The subspace embedding `Subtype.val : A →. X` is `(ρA, ρ)`-computable iff `ρA` computably
translates to the subspace restriction `ρ.restrict A`. -/
theorem isMultiComputable_subtypeVal_iff_computablyTranslates_restrict {X : Type*} {A : Set X}
    (ρA : MultiRepresentation A) (ρ : MultiRepresentation X) :
    IsMultiComputable ρA ρ ((Subtype.val : A → X) : A →. X) ↔
      ComputablyTranslates ρA (ρ.restrict A) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨F, hF, hreal⟩ := isMultiComputable_iff.mp h
    rw [isMultiRealizer_iff] at hreal
    refine computablyTranslates_iff_subset.mpr ⟨F, hF, fun f hf ↦ ?_⟩
    obtain ⟨a₀, ha₀⟩ := ρA.mem_dom_iff.mp hf
    obtain ⟨g, hgf, _⟩ := hreal ha₀ (Part.mem_some a₀.1)
    refine ⟨g, hgf, fun a ha ↦ ?_⟩
    obtain ⟨g', hg'f, hag'⟩ := hreal ha (Part.mem_some a.1)
    exact (MultiRepresentation.mem_restrict_iff _ _).mpr
      (Part.mem_unique hg'f hgf ▸ hag' : a.1 ∈ ρ g)
  · exact h.isMultiComputable_comp (subtypeVal_isMultiComputable_restrict ρ A)

/-- **Proposition 4.4**: The canonical embedding `haltingIntervalSet ↪ ℝ` is NOT
`((gammaSubbasis.restrict haltingIntervalSet).rhoMin, gammaSubbasis.rhoMin)`-computable. -/
theorem not_isMultiComputable_subtypeVal_rhoMin_haltingInterval :
    ¬ IsMultiComputable
        ((gammaSubbasis.restrict haltingIntervalSet).rhoMin
          (coversUniv_gammaSubbasis.restrict haltingIntervalSet))
        (gammaSubbasis.rhoMin coversUniv_gammaSubbasis)
        ((Subtype.val : haltingIntervalSet → ℝ) : haltingIntervalSet →. ℝ) := by
  intro hcomp
  rw [isMultiComputable_subtypeVal_iff_computablyTranslates_restrict] at hcomp
  exact not_computablyTranslates_restrict_rhoMin_gammaSubbasis_haltingInterval_cauchyRep
    (hcomp.trans
      (computablyEquiv_iff.mp
        cauchyRep_haltingInterval_computablyEquiv_restrict_rhoMin_gammaSubbasis).2)

/-- Literal universal negation of Proposition 4.4: the inclusion `A ↪ X` is not in general
`((S.restrict A).rhoMin, S.rhoMin)`-computable. -/
theorem not_forall_isMultiComputable_subtypeVal_rhoMin :
    ¬ ∀ (X : Type) (S : NumberedSubbasis X) (hcov : S.CoversUniv) (A : Set X),
        IsMultiComputable ((S.restrict A).rhoMin (hcov.restrict A)) (S.rhoMin hcov)
          ((Subtype.val : A → X) : A →. X) :=
  fun h ↦ not_isMultiComputable_subtypeVal_rhoMin_haltingInterval
    (h ℝ gammaSubbasis coversUniv_gammaSubbasis haltingIntervalSet)

/-- **Corollary 4.5**: On `haltingIntervalSet`,
`(gammaSubbasis.restrict haltingIntervalSet).rhoMin` is NOT computably equivalent to
`(gammaSubbasis.rhoMin coversUniv_gammaSubbasis).restrict`. -/
theorem not_computablyEquiv_restrict_rhoMin_gammaSubbasis_haltingInterval :
    ¬ ComputablyEquiv
        ((gammaSubbasis.restrict haltingIntervalSet).rhoMin
          (coversUniv_gammaSubbasis.restrict haltingIntervalSet))
        ((gammaSubbasis.rhoMin coversUniv_gammaSubbasis).restrict haltingIntervalSet) := by
  intro heqv
  exact not_isMultiComputable_subtypeVal_rhoMin_haltingInterval
    ((isMultiComputable_subtypeVal_iff_computablyTranslates_restrict _ _).mpr
      (computablyEquiv_iff.mp heqv).1)

/-- Literal universal negation of Corollary 4.5: `(S.restrict A).rhoMin` is not in general
computably equivalent to `(S.rhoMin).restrict A`. -/
theorem not_forall_restrict_rhoMin_computablyEquiv :
    ¬ ∀ (X : Type) (S : NumberedSubbasis X) (hcov : S.CoversUniv) (A : Set X),
        ComputablyEquiv ((S.restrict A).rhoMin (hcov.restrict A)) ((S.rhoMin hcov).restrict A) :=
  fun h ↦ not_computablyEquiv_restrict_rhoMin_gammaSubbasis_haltingInterval
    (h ℝ gammaSubbasis coversUniv_gammaSubbasis haltingIntervalSet)

/-! ## Proposition 5.6: Non-effectively-separable space `nonHaltingSet` -/

/-- Complement-of-halting subset of `ℝ`: `{n : ℝ | n ∉ Nat.Partrec.diagonalHaltingSet}`. -/
def nonHaltingSet : Set ℝ :=
  {x : ℝ | ∃ n : ℕ, n ∉ Nat.Partrec.diagonalHaltingSet ∧ x = (n : ℝ)}

theorem nonHaltingSet_def :
    nonHaltingSet = {x : ℝ | ∃ n : ℕ, n ∉ Nat.Partrec.diagonalHaltingSet ∧ x = (n : ℝ)} := by
  rfl

@[simp, grind =]
theorem mem_nonHaltingSet_iff {x : ℝ} :
    x ∈ nonHaltingSet ↔ ∃ n : ℕ, n ∉ Nat.Partrec.diagonalHaltingSet ∧ x = (n : ℝ) := Iff.rfl

private def nonHaltingNumbering : Numbering (Set.univ : Set nonHaltingSet) where
  toPFun n :=
    ⟨n ∉ Nat.Partrec.diagonalHaltingSet, fun hn ↦ ⟨⟨(n : ℝ), n, hn, rfl⟩, trivial⟩⟩
  surjective := fun ⟨⟨_, n, hn, hxn⟩, _⟩ ↦
    ⟨n, Part.mem_mk_iff.mpr ⟨hn, Subtype.ext (Subtype.ext hxn.symm)⟩⟩

/-- Non-effectively-separable computable metric space structure on `nonHaltingSet` whose dense
subset `Set.univ` is numbered by the identity on `ℕ` restricted to `diagonalHaltingSetᶜ`. -/
def nonHaltingCMS : ComputableMetricSpace nonHaltingSet where
  denseSet := Set.univ
  dense := dense_univ
  numbering := nonHaltingNumbering
  dist_computable :=
    dist_computable_of_ratMap nonHaltingNumbering computable_rat_ofNat fun n hn ↦ by
      have heq := Part.mem_unique (nonHaltingNumbering.eval_mem hn)
        (Part.mem_mk_iff.mpr ⟨nonHaltingNumbering.mem_dom_iff.mp hn, rfl⟩)
      exact congrArg (fun a : (Set.univ : Set nonHaltingSet) ↦ a.1.1) heq

private theorem mem_dom_nonHaltingNumbering_iff {n : ℕ} :
    n ∈ nonHaltingCMS.numbering.dom ↔ n ∉ Nat.Partrec.diagonalHaltingSet := by
  rw [nonHaltingCMS.numbering.mem_dom_iff]
  exact Iff.rfl

private theorem nonHaltingCMS_pt {n : ℕ} (hn : n ∈ nonHaltingCMS.numbering.dom) :
    (nonHaltingCMS.pt n hn).1 = (n : ℝ) := by
  rw [nonHaltingCMS.pt_def]
  have heq := Part.mem_unique (nonHaltingCMS.numbering.eval_mem hn)
    (Part.mem_mk_iff.mpr ⟨mem_dom_nonHaltingNumbering_iff.mp hn, rfl⟩)
  exact congrArg (fun a : (Set.univ : Set nonHaltingSet) ↦ a.1.1) heq

/-- **Proposition 5.6 (No computable `ρ_β^max`-points)**: In `nonHaltingCMS`, no point admits a
computable `nonHaltingCMS.ballNumbering.rhoMax`-name. -/
theorem not_exists_isComputablePoint_rhoMax_nonHalting :
    ¬ ∃ x : nonHaltingSet,
        (nonHaltingCMS.ballNumbering.rhoMax
          nonHaltingCMS.coversUniv_ballNumbering).IsComputablePoint x := by
  rintro ⟨x, hx⟩
  obtain ⟨f, hf_comp, hxf⟩ := (MultiRepresentation.isComputablePoint_iff _).mp hx
  rw [nonHaltingCMS.ballNumbering.mem_rhoMax_iff nonHaltingCMS.coversUniv_ballNumbering] at hxf
  have hiff : ∀ n : ℕ, (∃ i : ℕ, (f i).unpair.1 = n) ↔ n ∉ Nat.Partrec.diagonalHaltingSet := by
    intro n
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hnK ↦ ?_⟩
    · have hmem : f i ∈ Set.range f := Set.mem_range_self i
      rw [hxf] at hmem
      obtain ⟨hk, _⟩ := hmem
      exact mem_dom_nonHaltingNumbering_iff.mp
        (hi ▸ (nonHaltingCMS.mem_dom_ballNumbering_iff.mp hk).1)
    · have hdom_n : n ∈ nonHaltingCMS.numbering.dom := mem_dom_nonHaltingNumbering_iff.mpr hnK
      obtain ⟨r, hr⟩ := exists_rat_gt (dist x (nonHaltingCMS.pt n hdom_n))
      have hr_pos : 0 < r := Rat.cast_pos.mp ((dist_nonneg).trans_lt hr)
      let k := Nat.pair n (encodeRat r)
      have hk : k ∈ nonHaltingCMS.ballNumbering.dom := by
        rw [nonHaltingCMS.pair_mem_dom_ballNumbering_iff, ofNat_encodeRat]
        exact ⟨hdom_n, hr_pos⟩
      have hxk : x ∈ nonHaltingCMS.ballNumbering.setAt k hk := by
        rw [nonHaltingCMS.setAt_ballNumbering_pair hk, Metric.mem_ball]
        have hpt_eq :
            nonHaltingCMS.pt n (nonHaltingCMS.pair_mem_dom_ballNumbering_iff.mp hk).1 =
              nonHaltingCMS.pt n hdom_n := rfl
        rw [hpt_eq, ofNat_encodeRat]
        exact hr
      have hk_range : k ∈ Set.range f := (Set.ext_iff.mp hxf k).mpr ⟨hk, hxk⟩
      obtain ⟨i, hi⟩ := hk_range
      exact ⟨i, by rw [hi]; dsimp only [k]; rw [Nat.unpair_pair]⟩
  have hdec : ComputablePred fun p : ℕ × ℕ ↦ (f p.2).unpair.1 = p.1 :=
    Computable.computablePred
      (Primrec.eq.decide.to_comp.comp
        (Computable.fst.comp (Computable.unpair.comp (hf_comp.comp Computable.snd)))
        Computable.fst)
  have hre : REPred fun n : ℕ ↦ ∃ i : ℕ, (f i).unpair.1 = n := ComputablePred.rePred_exists hdec
  have hnot_re : REPred fun n ↦ n ∉ Nat.Partrec.diagonalHaltingSet :=
    REPred.of_eq hre fun n ↦ hiff n
  exact Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.not_rePred_not hnot_re

/-- Every point of `nonHaltingSet` is `nonHaltingCMS.cauchyRep`-computable. -/
theorem exists_isComputablePoint_cauchyRep_nonHalting :
    ∀ x : nonHaltingSet,
      (MultiRepresentation.ofRepresentation nonHaltingCMS.cauchyRep).IsComputablePoint x := by
  intro x
  obtain ⟨n, hnK, hxn⟩ := x.2
  have hdom : n ∈ nonHaltingCMS.numbering.dom := mem_dom_nonHaltingNumbering_iff.mpr hnK
  rw [MultiRepresentation.isComputablePoint_iff]
  refine ⟨fun _ ↦ n, Computable.const n, ?_⟩
  rw [MultiRepresentation.mem_ofRepresentation_iff, nonHaltingCMS.mem_cauchyRep_iff]
  have hpt_eq : nonHaltingCMS.pt n hdom = x := Subtype.ext (by rw [nonHaltingCMS_pt, hxn])
  refine ⟨fun _ ↦ hdom, fun i j _ ↦ ?_, ?_⟩
  · rw [dist_self]
    exact zpow_pos (by positivity) _
  · exact tendsto_const_nhds.congr fun _ ↦ hpt_eq.symm

/-- **Proposition 5.6 (`ρ_Cau ≰ ρ_β^max`)**: On `nonHaltingCMS`, `nonHaltingCMS.cauchyRep` does
not computably translate to `nonHaltingCMS.ballNumbering.rhoMax`. -/
theorem not_computablyTranslates_cauchyRep_rhoMax_nonHalting :
    ¬ ComputablyTranslates
        (MultiRepresentation.ofRepresentation nonHaltingCMS.cauchyRep)
        (nonHaltingCMS.ballNumbering.rhoMax nonHaltingCMS.coversUniv_ballNumbering) := by
  intro htrans
  obtain ⟨n₀, hn₀⟩ := Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.exists_neg
  let x₀ : nonHaltingSet := ⟨(n₀ : ℝ), n₀, hn₀, rfl⟩
  exact not_exists_isComputablePoint_rhoMax_nonHalting
    ⟨x₀, htrans.isComputablePoint (exists_isComputablePoint_cauchyRep_nonHalting x₀)⟩

/-- Universal negation of `M.cauchyRep ≤ M.ballNumbering.rhoMax` across general computable metric
spaces. -/
theorem not_forall_computablyTranslates_cauchyRep_rhoMax :
    ¬ ∀ (X : Type) [MetricSpace X] (M : ComputableMetricSpace X),
        ComputablyTranslates
          (MultiRepresentation.ofRepresentation M.cauchyRep)
          (M.ballNumbering.rhoMax M.coversUniv_ballNumbering) :=
  fun h ↦ not_computablyTranslates_cauchyRep_rhoMax_nonHalting (h nonHaltingSet nonHaltingCMS)

/-! ## Theorem 5.1: Complete representation reduction hierarchy -/

/-- Positive representation reduction hierarchy on any (non-necessarily effectively separable)
computable metric space `M`: `ρ_β^max ≤ ρ_Cau ≡ ρ_β^⊆̊ ≤ ρ_β^min`. -/
theorem computableMetricSpace_rep_hierarchy_pos {X : Type*} [MetricSpace X]
    (M : ComputableMetricSpace X) :
    ComputablyTranslates
        (M.ballNumbering.rhoMax M.coversUniv_ballNumbering)
        (MultiRepresentation.ofRepresentation M.cauchyRep) ∧
      ComputablyEquiv
        (MultiRepresentation.ofRepresentation M.cauchyRep)
        (M.ballNumbering.rhoStrong M.strongLt M.coversUniv_ballNumbering
          M.hasStrongNhdsBases_strongLt) ∧
      ComputablyEquiv
        (MultiRepresentation.ofRepresentation M.cauchyRep)
        (M.ballNumbering.rhoStrong M.strongLe M.coversUniv_ballNumbering
          M.hasStrongNhdsBases_strongLe) ∧
      ComputablyEquiv
        (MultiRepresentation.ofRepresentation M.cauchyRep)
        (M.ballNumbering.rhoSubStrong
          (M.ballNumbering.inducedStrongInclusion M.strongLt)
          M.hasStrongNhdsBases_strongLt.inducedStrongInclusion) ∧
      ComputablyTranslates
        (MultiRepresentation.ofRepresentation M.cauchyRep)
        (M.ballNumbering.rhoMin M.coversUniv_ballNumbering) :=
  ⟨M.rhoMax_computablyTranslates_cauchyRep,
    M.cauchyRep_computablyEquiv_rhoStrong,
    M.cauchyRep_computablyEquiv_rhoStrong_strongLe,
    M.cauchyRep_computablyEquiv_rhoSubStrong,
    M.cauchyRep_computablyTranslates_rhoMin⟩

/-- Positive representation reduction hierarchy on any effectively separable computable metric
space `M`: `ρ_β^max ≡ ρ_Cau ≡ ρ_β^⊆̊ ≤ ρ_β^min`. -/
theorem effectivelySeparableCMS_rep_hierarchy_pos {X : Type*} [MetricSpace X]
    {M : ComputableMetricSpace X} (htot : M.IsEffectivelySeparable) :
    ComputablyEquiv
        (MultiRepresentation.ofRepresentation M.cauchyRep)
        (M.ballNumbering.rhoMax M.coversUniv_ballNumbering) ∧
      ComputablyEquiv
        (MultiRepresentation.ofRepresentation M.cauchyRep)
        (M.ballNumbering.rhoStrong M.strongLt M.coversUniv_ballNumbering
          M.hasStrongNhdsBases_strongLt) ∧
      ComputablyEquiv
        (MultiRepresentation.ofRepresentation M.cauchyRep)
        (M.ballNumbering.rhoStrong M.strongLe M.coversUniv_ballNumbering
          M.hasStrongNhdsBases_strongLe) ∧
      ComputablyEquiv
        (MultiRepresentation.ofRepresentation M.cauchyRep)
        (M.ballNumbering.rhoSubStrong
          (M.ballNumbering.inducedStrongInclusion M.strongLt)
          M.hasStrongNhdsBases_strongLt.inducedStrongInclusion) ∧
      ComputablyTranslates
        (MultiRepresentation.ofRepresentation M.cauchyRep)
        (M.ballNumbering.rhoMin M.coversUniv_ballNumbering) :=
  ⟨htot.cauchyRep_computablyEquiv_rhoMax,
    M.cauchyRep_computablyEquiv_rhoStrong,
    M.cauchyRep_computablyEquiv_rhoStrong_strongLe,
    M.cauchyRep_computablyEquiv_rhoSubStrong,
    M.cauchyRep_computablyTranslates_rhoMin⟩

/-- **Theorem 5.1 (General computable metric spaces)**: On every computable metric space `M`,
`ρ_β^max ≤ ρ_Cau ≡ ρ_β^⊆̊ ≤ ρ_β^min`, and neither `≤` reverses in general. -/
theorem computableMetricSpace_rep_hierarchy :
    (∀ {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X),
      ComputablyTranslates
          (M.ballNumbering.rhoMax M.coversUniv_ballNumbering)
          (MultiRepresentation.ofRepresentation M.cauchyRep) ∧
        ComputablyEquiv
          (MultiRepresentation.ofRepresentation M.cauchyRep)
          (M.ballNumbering.rhoStrong M.strongLt M.coversUniv_ballNumbering
            M.hasStrongNhdsBases_strongLt) ∧
        ComputablyEquiv
          (MultiRepresentation.ofRepresentation M.cauchyRep)
          (M.ballNumbering.rhoStrong M.strongLe M.coversUniv_ballNumbering
            M.hasStrongNhdsBases_strongLe) ∧
        ComputablyEquiv
          (MultiRepresentation.ofRepresentation M.cauchyRep)
          (M.ballNumbering.rhoSubStrong
            (M.ballNumbering.inducedStrongInclusion M.strongLt)
            M.hasStrongNhdsBases_strongLt.inducedStrongInclusion) ∧
        ComputablyTranslates
          (MultiRepresentation.ofRepresentation M.cauchyRep)
          (M.ballNumbering.rhoMin M.coversUniv_ballNumbering)) ∧
      (∃ (X : Type) (_ : MetricSpace X) (M : ComputableMetricSpace X),
        ¬ ComputablyTranslates
            (MultiRepresentation.ofRepresentation M.cauchyRep)
            (M.ballNumbering.rhoMax M.coversUniv_ballNumbering)) ∧
      (∃ (X : Type) (_ : MetricSpace X) (M : ComputableMetricSpace X),
        ¬ ComputablyTranslates
            (M.ballNumbering.rhoMin M.coversUniv_ballNumbering)
            (MultiRepresentation.ofRepresentation M.cauchyRep)) :=
  ⟨fun M ↦ computableMetricSpace_rep_hierarchy_pos M,
    ⟨nonHaltingSet, inferInstance, nonHaltingCMS,
      not_computablyTranslates_cauchyRep_rhoMax_nonHalting⟩,
    ⟨haltingIntervalSet, inferInstance, haltingIntervalCMS,
      not_computablyTranslates_rhoMin_ballNumbering_haltingInterval_cauchyRep⟩⟩

/-- **Theorem 5.1 (Effectively separable computable metric spaces)**: On every effectively
separable computable metric space `M`, `ρ_β^max ≡ ρ_Cau ≡ ρ_β^⊆̊ ≤ ρ_β^min`, and the remaining `≤`
can be strict. -/
theorem effectivelySeparableCMS_rep_hierarchy :
    (∀ {X : Type*} [MetricSpace X] (M : ComputableMetricSpace X),
      M.IsEffectivelySeparable →
        ComputablyEquiv
            (MultiRepresentation.ofRepresentation M.cauchyRep)
            (M.ballNumbering.rhoMax M.coversUniv_ballNumbering) ∧
          ComputablyEquiv
            (MultiRepresentation.ofRepresentation M.cauchyRep)
            (M.ballNumbering.rhoStrong M.strongLt M.coversUniv_ballNumbering
              M.hasStrongNhdsBases_strongLt) ∧
          ComputablyEquiv
            (MultiRepresentation.ofRepresentation M.cauchyRep)
            (M.ballNumbering.rhoStrong M.strongLe M.coversUniv_ballNumbering
              M.hasStrongNhdsBases_strongLe) ∧
          ComputablyEquiv
            (MultiRepresentation.ofRepresentation M.cauchyRep)
            (M.ballNumbering.rhoSubStrong
              (M.ballNumbering.inducedStrongInclusion M.strongLt)
              M.hasStrongNhdsBases_strongLt.inducedStrongInclusion) ∧
          ComputablyTranslates
            (MultiRepresentation.ofRepresentation M.cauchyRep)
            (M.ballNumbering.rhoMin M.coversUniv_ballNumbering)) ∧
      (∃ (X : Type) (_ : MetricSpace X) (M : ComputableMetricSpace X),
        M.IsEffectivelySeparable ∧
          ¬ ComputablyTranslates
              (M.ballNumbering.rhoMin M.coversUniv_ballNumbering)
              (MultiRepresentation.ofRepresentation M.cauchyRep)) :=
  ⟨fun _ htot ↦ effectivelySeparableCMS_rep_hierarchy_pos htot,
    ⟨haltingIntervalSet, inferInstance, haltingIntervalCMS,
      isEffectivelySeparable_haltingIntervalCMS,
      not_computablyTranslates_rhoMin_ballNumbering_haltingInterval_cauchyRep⟩⟩

end Papers.arxiv_2311_15861
