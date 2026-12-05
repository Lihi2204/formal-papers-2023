module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leif Eriksson, Victor Lagerkvist, "A Fast
   Algorithm for Consistency Checking Partially Ordered Time", arXiv:2305.15917,
   https://arxiv.org/abs/2305.15917. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15917.Defs
public import Papers.arxiv_2305_15917.BasicLemmas
public import Papers.arxiv_2305_15917.RankOrder
public import Papers.arxiv_2305_15917.Reduction
public import Papers.arxiv_2305_15917.PolyTimeBase
public import Papers.arxiv_2305_15917.PolyTimeFourCons
public import Papers.arxiv_2305_15917.PolyTimePathChain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Deterministic Reduction `rTotalMat` (Lemma `lem:Rpoly`)

This module constructs `pickNextPairMat`, `orientCls`, `rTotalStepMat`, and `rTotalMat`, proves
1-to-1 agreement with `rTotal`, and certifies polynomial-time computability (**Lemma `lem:Rpoly`**,
repaired).
-/

public section

namespace Papers.arxiv_2305_15917

open Turing.MultiTapeTM

/-! ### `pickNextPairMat`, `orientCls`, and `rTotalMat` (Lemma `lem:Rpoly`) -/

/-- Exact `poRank` computed from layer list `cls`. -/
public def poRankMat (n : ℕ) (cls : List ℕ) (x : ℕ) : ℕ :=
  ((List.range n).filter fun w => decide (cls.getD w 0 < cls.getD x 0)).length

/-- Exact injective pair key `poRank P x * n^2 + x * n + y`. -/
public def pairKeyMat (n : ℕ) (cls : List ℕ) (x y : ℕ) : ℕ :=
  poRankMat n cls x * (n * n) + x * n + y

private theorem poRankMat_eq (n : ℕ) (cls : List ℕ) (x : Fin n) :
    poRankMat n cls x.val = poRank (poOfLayer fun i : Fin n => cls.getD i.val 0) x := by
  classical
  unfold poRankMat
  rw [poRank_eq_card_filter]
  have hlen : ((List.range n).filter fun w => decide (cls.getD w 0 < cls.getD x.val 0)).length =
      (Finset.univ.filter fun w : Fin n => cls.getD w.val 0 < cls.getD x.val 0).card := by
    have hnodup : ((List.range n).filter fun w =>
        decide (cls.getD w 0 < cls.getD x.val 0)).Nodup := List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    have hbij : ((List.range n).filter fun w =>
        decide (cls.getD w 0 < cls.getD x.val 0)).toFinset =
        (Finset.univ.filter fun w : Fin n =>
          cls.getD w.val 0 < cls.getD x.val 0).image Fin.val := by
      ext w
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
        Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hw, hlt⟩ => ⟨⟨w, hw⟩, hlt, rfl⟩, fun ⟨wf, hlt, heq⟩ => heq ▸ ⟨wf.isLt, hlt⟩⟩
    rw [hbij, Finset.card_image_of_injective _ Fin.val_injective]
  rw [hlen]
  congr 1

/-- All `(x, y)` pairs with `x < n, y < n`. -/
private def allPairs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun x => (List.range n).map fun y => (x, y)

/-- Unique minimum-key pair `(x, y)` satisfying `pred x y`, or `(n, n)` if none exists. -/
private def minKeyPairMat (n : ℕ) (cls : List ℕ) (pred : ℕ → ℕ → Bool) : ℕ × ℕ :=
  let ps := allPairs n
  (ps.filter fun p =>
    pred p.1 p.2 &&
    ps.all fun q => !pred q.1 q.2 || decide (pairKeyMat n cls p.1 p.2 ≤ pairKeyMat n cls q.1 q.2)
  ).headD (n, n)

private theorem pairKeyMat_inj {n : ℕ} {cls : List ℕ} {p q : Fin n × Fin n}
    (h : pairKeyMat n cls p.1.val p.2.val = pairKeyMat n cls q.1.val q.2.val) : p = q := by
  unfold pairKeyMat at h
  have hp1 := p.1.isLt; have hp2 := p.2.isLt; have hq1 := q.1.isLt; have hq2 := q.2.isLt
  have h2 : p.2.val = q.2.val := by
    have hm1 : (poRankMat n cls p.1.val * (n * n) + p.1.val * n + p.2.val) % n = p.2.val := by
      have : poRankMat n cls p.1.val * (n * n) + p.1.val * n =
          (poRankMat n cls p.1.val * n + p.1.val) * n := by ring
      rw [this, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp2]
    have hm2 : (poRankMat n cls q.1.val * (n * n) + q.1.val * n + q.2.val) % n = q.2.val := by
      have : poRankMat n cls q.1.val * (n * n) + q.1.val * n =
          (poRankMat n cls q.1.val * n + q.1.val) * n := by ring
      rw [this, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hq2]
    rw [← hm1, h, hm2]
  have h1 : p.1.val = q.1.val := by
    have hdiv : poRankMat n cls p.1.val * n + p.1.val = poRankMat n cls q.1.val * n + q.1.val := by
      have hpos : 0 < n := by omega
      have h' : (poRankMat n cls p.1.val * n + p.1.val) * n + p.2.val =
          (poRankMat n cls q.1.val * n + q.1.val) * n + q.2.val := by nlinarith
      rw [h2] at h'
      have h'' : (poRankMat n cls p.1.val * n + p.1.val) * n =
          (poRankMat n cls q.1.val * n + q.1.val) * n := by omega
      exact Nat.eq_of_mul_eq_mul_right hpos h''
    have hm1 : (poRankMat n cls p.1.val * n + p.1.val) % n = p.1.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp1]
    have hm2 : (poRankMat n cls q.1.val * n + q.1.val) % n = q.1.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hq1]
    rw [← hm1, hdiv, hm2]
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

private theorem minKeyPairMat_spec (n : ℕ) (cls : List ℕ) (pred : ℕ → ℕ → Bool)
    (S : Finset (Fin n × Fin n))
    (hS : ∀ p : Fin n × Fin n, p ∈ S ↔ pred p.1.val p.2.val = true) :
    let key : Fin n × Fin n → ℕ := fun p =>
      poRank (poOfLayer fun i : Fin n => cls.getD i.val 0) p.1 * (n * n) + p.1.val * n + p.2.val
    (∀ hne : S.Nonempty,
      let p0 := Classical.choose (Finset.exists_min_image S key hne)
      minKeyPairMat n cls pred = (p0.1.val, p0.2.val)) ∧
    (¬ S.Nonempty → (minKeyPairMat n cls pred).1 = n) := by
  intro key
  have hkey_eq : ∀ p : Fin n × Fin n, key p = pairKeyMat n cls p.1.val p.2.val := fun p => by
    simp [key, pairKeyMat, poRankMat_eq]
  have hmem_ap : ∀ x y, (x, y) ∈ allPairs n ↔ x < n ∧ y < n := fun x y => by
    simp [allPairs]
  constructor
  · intro hne
    set p0 := Classical.choose (Finset.exists_min_image S key hne)
    have hp0 := Classical.choose_spec (Finset.exists_min_image S key hne)
    set filt := (allPairs n).filter fun p =>
      pred p.1 p.2 &&
      (allPairs n).all fun q =>
        !pred q.1 q.2 || decide (pairKeyMat n cls p.1 p.2 ≤ pairKeyMat n cls q.1 q.2)
    have hmem0 : (p0.1.val, p0.2.val) ∈ filt := by
      rw [List.mem_filter]
      refine ⟨(hmem_ap _ _).mpr ⟨p0.1.isLt, p0.2.isLt⟩, ?_⟩
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_true_eq]
      refine ⟨(hS p0).mp hp0.1, fun q hq => ?_⟩
      obtain ⟨hq1, hq2⟩ := (hmem_ap q.1 q.2).mp hq
      by_cases hpq : pred q.1 q.2 = true
      · right
        rw [← hkey_eq p0, ← hkey_eq (⟨q.1, hq1⟩, ⟨q.2, hq2⟩)]
        exact hp0.2 (⟨q.1, hq1⟩, ⟨q.2, hq2⟩) ((hS _).mpr hpq)
      · left; exact Bool.eq_false_iff.mpr hpq
    have huniq : ∀ p ∈ filt, p = (p0.1.val, p0.2.val) := by
      intro p hp
      rw [List.mem_filter] at hp
      obtain ⟨hp1, hp2⟩ := (hmem_ap p.1 p.2).mp hp.1
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_true_eq] at hp
      let pf : Fin n × Fin n := (⟨p.1, hp1⟩, ⟨p.2, hp2⟩)
      have hpf : pf ∈ S := (hS pf).mpr hp.2.1
      have hle1 : key pf ≤ key p0 := by
        rw [hkey_eq, hkey_eq]
        rcases hp.2.2 (p0.1.val, p0.2.val) ((hmem_ap _ _).mpr ⟨p0.1.isLt, p0.2.isLt⟩) with hf | hle
        · exact absurd ((hS p0).mp hp0.1) (by simp [hf])
        · exact hle
      have hle2 : key p0 ≤ key pf := hp0.2 pf hpf
      have heq_key : pairKeyMat n cls pf.1.val pf.2.val = pairKeyMat n cls p0.1.val p0.2.val := by
        rw [← hkey_eq, ← hkey_eq]; omega
      have := pairKeyMat_inj heq_key
      exact Prod.ext (congrArg (fun z => z.1.val) this) (congrArg (fun z => z.2.val) this)
    cases hf : filt with
    | nil => rw [hf] at hmem0; simp at hmem0
    | cons hd tl =>
      have := huniq hd (by simp [hf])
      simpa [minKeyPairMat, filt, hf] using this
  · intro hnot
    have hemp : ((allPairs n).filter fun p =>
        pred p.1 p.2 &&
        (allPairs n).all fun q =>
          !pred q.1 q.2 || decide (pairKeyMat n cls p.1 p.2 ≤ pairKeyMat n cls q.1 q.2)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp
      obtain ⟨hp1, hp2⟩ := (hmem_ap p.1 p.2).mp hp
      have hf : pred p.1 p.2 = false := Bool.eq_false_iff.mpr fun ht =>
        hnot ⟨(⟨p.1, hp1⟩, ⟨p.2, hp2⟩), (hS _).mpr ht⟩
      simp [hf]
    simp [minKeyPairMat, hemp]

/-- Polynomial-time next-pair selector agreeing 1-to-1 with `pickNextPair`. -/
public def pickNextPairMat (n : ℕ) (cls : List ℕ) (M : List Bool) : ℕ × ℕ :=
  let p2 := minKeyPairMat n cls fun x y =>
    (x != y) && (cls.getD x 0 == cls.getD y 0) && !matGet n M x y 1
  if p2.1 < n then p2
  else
    let pU := minKeyPairMat n cls fun x y =>
      (x != y) && (cls.getD x 0 == cls.getD y 0) &&
      pathChainPairMat n cls M x y && !pathChainPairMat n cls M y x
    if pU.1 < n then pU
    else
      let pS := minKeyPairMat n cls fun x y =>
        (x != y) && (cls.getD x 0 == cls.getD y 0) &&
        pathChainPairMat n cls M x y && pathChainPairMat n cls M y x
      if pS.1 < n then pS
      else
        minKeyPairMat n cls fun x y =>
          (x != y) && (cls.getD x 0 == cls.getD y 0)

/-- Exact agreement between `pickNextPairMat` and `pickNextPair`. -/
public theorem pickNextPairMat_eq (n : ℕ) (cls : List ℕ) (M : List Bool)
    (hM : composePO (poOfLayer fun i : Fin n => cls.getD i.val 0) (matToMrn n M) = matToMrn n M) :
    let P := poOfLayer fun i : Fin n => cls.getD i.val 0
    (∀ p : Fin n × Fin n, pickNextPair P (matToMrn n M) = some p →
      pickNextPairMat n cls M = (p.1.val, p.2.val)) ∧
    (pickNextPair P (matToMrn n M) = none → (pickNextPairMat n cls M).1 = n) := by
  classical
  intro P
  have hpar_iff : ∀ p : Fin n × Fin n,
      inducedRel P p.1 p.2 = .par ↔
        ((p.1.val != p.2.val) && (cls.getD p.1.val 0 == cls.getD p.2.val 0)) = true := by
    intro p
    rw [inducedRel_poOfLayer]
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
    constructor
    · intro h
      by_cases he : p.1 = p.2
      · simp [he] at h
      · simp only [he, ↓reduceIte] at h
        split_ifs at h with c1 c2
        exact ⟨fun h' => he (Fin.ext h'), by omega⟩
    · rintro ⟨hne, heq⟩
      have he : p.1 ≠ p.2 := fun h => hne (congrArg Fin.val h)
      simp only [he, ↓reduceIte]
      rw [heq]
      simp
  have h2_spec := minKeyPairMat_spec n cls
    (fun x y => (x != y) && (cls.getD x 0 == cls.getD y 0) && !matGet n M x y 1)
    ((Finset.univ.filter fun p : Fin n × Fin n => inducedRel P p.1 p.2 = .par).filter fun p =>
      .gt ∉ matToMrn n M p.1 p.2)
    (fun p => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_matToMrn_iff, PotRel.toIdx_gt,
        Bool.and_eq_true, Bool.not_eq_true', hpar_iff p]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, Bool.eq_false_iff.mpr h2⟩,
        fun ⟨h1, h2⟩ => ⟨h1, by simp [h2]⟩⟩)
  have hU_spec := minKeyPairMat_spec n cls
    (fun x y => (x != y) && (cls.getD x 0 == cls.getD y 0) &&
      pathChainPairMat n cls M x y && !pathChainPairMat n cls M y x)
    ((Finset.univ.filter fun p : Fin n × Fin n => inducedRel P p.1 p.2 = .par).filter fun p =>
      IsPathChainPair P (matToMrn n M) p.1 p.2 ∧ ¬ IsPathChainPair P (matToMrn n M) p.2 p.1)
    (fun p => by
      have hp := hpar_iff p
      dsimp only [P] at hp ⊢
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, Bool.not_eq_true',
        hp, ← pathChainPairMat_iff n cls M hM]
      constructor
      · rintro ⟨hp', h1, h2⟩; exact ⟨⟨hp', h1⟩, Bool.eq_false_iff.mpr h2⟩
      · rintro ⟨⟨hp', h1⟩, h2⟩; exact ⟨hp', h1, by simp [h2]⟩)
  have hS_spec := minKeyPairMat_spec n cls
    (fun x y => (x != y) && (cls.getD x 0 == cls.getD y 0) &&
      pathChainPairMat n cls M x y && pathChainPairMat n cls M y x)
    ((Finset.univ.filter fun p : Fin n × Fin n => inducedRel P p.1 p.2 = .par).filter fun p =>
      IsPathChainPair P (matToMrn n M) p.1 p.2 ∧ IsPathChainPair P (matToMrn n M) p.2 p.1)
    (fun p => by
      have hp := hpar_iff p
      dsimp only [P] at hp ⊢
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        hp, ← pathChainPairMat_iff n cls M hM, and_assoc])
  have hP_spec := minKeyPairMat_spec n cls
    (fun x y => (x != y) && (cls.getD x 0 == cls.getD y 0))
    (Finset.univ.filter fun p : Fin n × Fin n => inducedRel P p.1 p.2 = .par)
    (fun p => by simp [hpar_iff p])
  unfold pickNextPairMat
  dsimp only
  by_cases h2 : ((Finset.univ.filter fun p : Fin n × Fin n => inducedRel P p.1 p.2 = .par).filter
      fun p => .gt ∉ matToMrn n M p.1 p.2).Nonempty
  · rw [pickNextPair_eq_of_r2 P (matToMrn n M) h2, h2_spec.1 h2]
    simp only [Fin.isLt, ↓reduceIte]
    exact ⟨fun p hp => by injection hp with hp; subst hp; rfl, fun h => by cases h⟩
  · rw [h2_spec.2 h2]
    simp only [lt_self_iff_false, ↓reduceIte]
    by_cases hU : ((Finset.univ.filter fun p : Fin n × Fin n => inducedRel P p.1 p.2 = .par).filter
        fun p => IsPathChainPair P (matToMrn n M) p.1 p.2 ∧
          ¬ IsPathChainPair P (matToMrn n M) p.2 p.1).Nonempty
    · rw [pickNextPair_eq_of_u P (matToMrn n M) h2 hU, hU_spec.1 hU]
      simp only [Fin.isLt, ↓reduceIte]
      exact ⟨fun p hp => by injection hp with hp; subst hp; rfl, fun h => by cases h⟩
    · rw [hU_spec.2 hU]
      simp only [lt_self_iff_false, ↓reduceIte]
      by_cases hS : ((Finset.univ.filter fun p : Fin n × Fin n =>
          inducedRel P p.1 p.2 = .par).filter
          fun p => IsPathChainPair P (matToMrn n M) p.1 p.2 ∧
            IsPathChainPair P (matToMrn n M) p.2 p.1).Nonempty
      · rw [pickNextPair_eq_of_s P (matToMrn n M) h2 hU hS, hS_spec.1 hS]
        simp only [Fin.isLt, ↓reduceIte]
        exact ⟨fun p hp => by injection hp with hp; subst hp; rfl, fun h => by cases h⟩
      · rw [hS_spec.2 hS]
        simp only [lt_self_iff_false, ↓reduceIte]
        by_cases hP : (Finset.univ.filter fun p : Fin n × Fin n =>
            inducedRel P p.1 p.2 = .par).Nonempty
        · rw [pickNextPair_eq_of_par P (matToMrn n M) h2 hU hS hP, hP_spec.1 hP]
          exact ⟨fun p hp => by injection hp with hp; subst hp; rfl, fun h => by cases h⟩
        · rw [pickNextPair_eq_none P (matToMrn n M) hP, hP_spec.2 hP]
          exact ⟨fun p hp => (by cases hp), fun _ => rfl⟩

/-- Layer-list realization of `orientPair P hTOP hpar`: keeps layers `< cls[x]` fixed, keeps `x` at
`cls[x]`, and shifts all other elements with layer `≥ cls[x]` up by `1`. -/
public def orientCls (n : ℕ) (cls : List ℕ) (x : ℕ) : List ℕ :=
  let cx := cls.getD x 0
  (List.range n).map fun z =>
    let cz := cls.getD z 0
    if cz < cx then cz else if z == x then cx else cz + 1

/-- Exact partial-order equality `poOfLayer (orientCls ...) = orientPair (poOfLayer ...)`. -/
public theorem poOfLayer_orientCls_eq {n : ℕ} (cls : List ℕ) {x y : Fin n}
    (hTOP : IsTOP (poOfLayer fun i : Fin n => cls.getD i.val 0))
    (hpar : inducedRel (poOfLayer fun i : Fin n => cls.getD i.val 0) x y = .par) :
    poOfLayer (fun i : Fin n => (orientCls n cls x.val).getD i.val 0) =
      orientPair (poOfLayer fun i : Fin n => cls.getD i.val 0) hTOP hpar := by
  have hget : ∀ z : Fin n, (orientCls n cls x.val).getD z.val 0 =
      if cls.getD z.val 0 < cls.getD x.val 0 then cls.getD z.val 0
      else if z = x then cls.getD x.val 0 else cls.getD z.val 0 + 1 := by
    intro z
    unfold orientCls
    rw [List.getD, List.getElem?_eq_getElem (by simp [z.isLt])]
    simp only [Option.getD_some, List.getElem_map, List.getElem_range]
    by_cases hzx : z = x
    · subst hzx; simp
    · have hne : (z.val == x.val) = false := beq_false_of_ne (fun h => hzx (Fin.ext h))
      simp [hzx, hne]
  have hxy_ne : x ≠ y := fun h => by subst h; simp [inducedRel_self] at hpar
  have hcx_eq_cy : cls.getD x.val 0 = cls.getD y.val 0 := by
    rw [inducedRel_poOfLayer] at hpar
    simp only [hxy_ne, ↓reduceIte] at hpar
    split_ifs at hpar with c1 c2
    omega
  have hlayer_ne : ∀ z : Fin n, z ≠ x → z ≠ y → cls.getD z.val 0 ≠ cls.getD x.val 0 := by
    intro z hzx hzy heq
    have hxz : inducedRel (poOfLayer fun i : Fin n => cls.getD i.val 0) x z = .par := by
      rw [inducedRel_poOfLayer]; simp only [hzx.symm, ↓reduceIte]; rw [heq]; simp
    exact hzy (hTOP x y z hxy_ne.symm hzx hpar hxz).symm
  apply PartialOrder.ext
  intro u v
  change (u = v ∨ (orientCls n cls x.val).getD u.val 0 < (orientCls n cls x.val).getD v.val 0) ↔
    ((u = v ∨ cls.getD u.val 0 < cls.getD v.val 0) ∨ (u = x ∧ v = y))
  rw [hget u, hget v]
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, false_or]
    by_cases hux : u = x <;> by_cases hvy : v = y
    · subst u; subst v
      simp only [hxy_ne.symm, ↓reduceIte, lt_self_iff_false, hcx_eq_cy, and_self, or_true, iff_true]
      omega
    · subst u
      have hvx : v ≠ x := fun h => huv h.symm
      have hne_vx := hlayer_ne v hvx hvy
      simp only [lt_self_iff_false, ↓reduceIte, hvy, and_false, or_false]
      split_ifs <;> omega
    · subst v
      have huy : u ≠ y := fun h => huv h
      have hne_ux := hlayer_ne u hux huy
      rw [hcx_eq_cy] at hne_ux
      simp only [hux, hxy_ne.symm, ↓reduceIte, hcx_eq_cy, false_and, or_false]
      split_ifs <;> omega
    · simp only [hux, hvy, and_false, or_false]
      by_cases hvx : v = x
      · subst v
        by_cases huy : u = y
        · subst u
          simp only [↓reduceIte, lt_self_iff_false]
          rw [hcx_eq_cy]; simp
        · have hne' := hlayer_ne u hux huy
          simp only [↓reduceIte, lt_self_iff_false]
          split_ifs <;> omega
      · simp only [hvx, ↓reduceIte]
        by_cases huy : u = y
        · subst u
          have hne_vx := hlayer_ne v hvx hvy
          simp only [hcx_eq_cy, lt_self_iff_false, ↓reduceIte]
          split_ifs <;> omega
        · have hne_ux := hlayer_ne u hux huy
          have hne_vx := hlayer_ne v hvx hvy
          split_ifs <;> omega

/-- One step of `rTotalMat`: run 4-consistency on `P ∘ f`, pick next pair, and orient if found. -/
public def rTotalStepMat (n : ℕ) (M₀ : List Bool) (cls : List ℕ) : List ℕ :=
  let M := fourConsClosureMat n (composePOMat n cls M₀)
  let p := pickNextPairMat n cls M
  if p.1 < n then orientCls n cls p.1 else cls

/-- Polynomial-time deterministic reduction `rTotalMat` (`n` steps of `rTotalStepMat`). -/
public def rTotalMat (n : ℕ) (M₀ : List Bool) (cls : List ℕ) : List ℕ :=
  (rTotalStepMat n M₀)^[n] cls

/-- Exact agreement between `rTotalMat` and `rTotal`. -/
public theorem poOfLayer_rTotalMat_eq {n : ℕ} (M₀ : List Bool) (cls : List ℕ)
    (hTOP : IsTOP (poOfLayer fun i : Fin n => cls.getD i.val 0)) :
    poOfLayer (fun i : Fin n => (rTotalMat n M₀ cls).getD i.val 0) =
      rTotal (poOfLayer fun i : Fin n => cls.getD i.val 0) hTOP (matToMrn n M₀) := by
  unfold rTotalMat
  rw [rTotal_eq_rTotalAux]
  have hiter : ∀ (k : ℕ) (c : List ℕ)
      (hT : IsTOP (poOfLayer fun i : Fin n => c.getD i.val 0)),
      poOfLayer (fun i : Fin n => ((rTotalStepMat n M₀)^[k] c).getD i.val 0) =
        rTotalAux k (poOfLayer fun i : Fin n => c.getD i.val 0) hT (matToMrn n M₀) := by
    intro k
    induction k with
    | zero => intro c _; exact (rTotalAux_zero _ _ _).symm
    | succ k ih =>
      intro c hT
      rw [Function.iterate_succ_apply, rTotalAux_succ]
      set P := poOfLayer fun i : Fin n => c.getD i.val 0
      set M := fourConsClosureMat n (composePOMat n c M₀)
      have hstep_c : rTotalStepMat n M₀ c =
          if (pickNextPairMat n c M).1 < n then orientCls n c (pickNextPairMat n c M).1 else c :=
        rfl
      rw [hstep_c]
      have hM_eq : matToMrn n M = fourConsistentClosure (composePO P (matToMrn n M₀)) := by
        rw [matToMrn_fourConsClosureMat, matToMrn_composePOMat]
      have hM_comp : composePO P (matToMrn n M) = matToMrn n M := by
        rw [hM_eq]
        exact composePO_eq_self_of_le (fourConsistentClosure_le _) (composePO_idem _ _)
      have hpick := pickNextPairMat_eq n c M hM_comp
      rw [← hM_eq]
      cases hp : pickNextPair P (matToMrn n M) with
      | none =>
        have hge : ¬ (pickNextPairMat n c M).1 < n := by rw [hpick.2 hp]; omega
        simp only [hge, ↓reduceIte]
        have hstep_fix : ∀ m,
            poOfLayer (fun i : Fin n => ((rTotalStepMat n M₀)^[m] c).getD i.val 0) = P := by
          intro m
          induction m with
          | zero => rfl
          | succ m ihm =>
            rw [Function.iterate_succ_apply]
            have hst : rTotalStepMat n M₀ c = c := by
              unfold rTotalStepMat; simp [M, hge]
            rw [hst]; exact ihm
        exact hstep_fix k
      | some p =>
        have hp_eq := hpick.1 p hp
        have hpar : inducedRel P p.1 p.2 = .par := (pickNextPair_spec P (matToMrn n M)).1 p hp
        have hpar' : inducedRel (poOfLayer fun i : Fin n => c.getD i.val 0) p.1 p.2 = .par := hpar
        rw [hp_eq]
        simp only [p.1.isLt, ↓reduceIte, hpar', ↓reduceDIte]
        have hT' : IsTOP (poOfLayer fun i : Fin n => (orientCls n c p.1.val).getD i.val 0) := by
          rw [poOfLayer_orientCls_eq c hT hpar]
          exact isTOP_orientPair hT hpar
        rw [ih (orientCls n c p.1.val) hT']
        congr 1
        exact poOfLayer_orientCls_eq c hT hpar
  exact hiter n cls hTOP

private theorem computableInPolyTime_poRankMat :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ => poRankMat p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encUnary)) encUnary) encUnary := by
  unfold poRankMat
  let encP := encPair (encPair encUnary (encList encUnary)) encUnary
  have hn : ComputableInPolyTime (fun p => p.1.1) encP encUnary := by fun_prop
  have hcls : ComputableInPolyTime (fun p => p.1.2) encP (encList encUnary) := by fun_prop
  have hx : ComputableInPolyTime (fun p => p.2) encP encUnary := by fun_prop
  have hfilt : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × ℕ =>
        (List.range p.1.1).filter fun w => decide (p.1.2.getD w 0 < p.1.2.getD p.2 0))
      encP (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.unary_range' hn) ?_
    let encQ := encPair encP encUnary
    have qcls : ComputableInPolyTime (fun q => q.1.1.2) encQ (encList encUnary) := by fun_prop
    have qx : ComputableInPolyTime (fun q => q.1.2) encQ encUnary := by fun_prop
    have qw : ComputableInPolyTime (fun q => q.2) encQ encUnary := by fun_prop
    exact ComputableInPolyTime.unary_lt'
      (ComputableInPolyTime.listGetDWithInput qcls qw 0)
      (ComputableInPolyTime.listGetDWithInput qcls qx 0)
  exact (ComputableInPolyTime.length encUnary).comp hfilt

private theorem computableInPolyTime_pairKeyMat :
    ComputableInPolyTime (fun p : ((ℕ × List ℕ) × ℕ) × ℕ => pairKeyMat p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary (encList encUnary)) encUnary) encUnary) encUnary := by
  unfold pairKeyMat
  let encP := encPair (encPair (encPair encUnary (encList encUnary)) encUnary) encUnary
  have hn : ComputableInPolyTime (fun p => p.1.1.1) encP encUnary := by fun_prop
  have hx : ComputableInPolyTime (fun p => p.1.2) encP encUnary := by fun_prop
  have hy : ComputableInPolyTime (fun p => p.2) encP encUnary := by fun_prop
  have hrank : ComputableInPolyTime (fun p => poRankMat p.1.1.1 p.1.1.2 p.1.2) encP encUnary :=
    computableInPolyTime_poRankMat.comp (by fun_prop)
  exact ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' hrank (ComputableInPolyTime.unary_mul' hn hn))
      (ComputableInPolyTime.unary_mul' hx hn))
    hy

private theorem computableInPolyTime_minKeyPairMat {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {cls : γ → List ℕ} {pred : γ → ℕ → ℕ → Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hcls : ComputableInPolyTime cls encIn (encList encUnary))
    (hpred : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ => pred q.1.1 q.1.2 q.2)
      (encPair (encPair encIn encUnary) encUnary) encBool) :
    ComputableInPolyTime (fun x => minKeyPairMat (n x) (cls x) (pred x))
      encIn (encPair encUnary encUnary) := by
  unfold minKeyPairMat
  have hall : ComputableInPolyTime (fun x => allPairs (n x)) encIn
      (encList (encPair encUnary encUnary)) := by
    unfold allPairs
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.unary_range' hn) ?_
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.unary_range' (hn.comp (by fun_prop))) ?_
    let encT := encPair (encPair encIn encUnary) encUnary
    exact (by fun_prop : ComputableInPolyTime (fun t => t.1.2) encT encUnary).prod
      (by fun_prop : ComputableInPolyTime (fun t => t.2) encT encUnary)
  have hfilt : ComputableInPolyTime
      (fun x => (allPairs (n x)).filter fun p =>
        pred x p.1 p.2 &&
        (allPairs (n x)).all fun q =>
          !pred x q.1 q.2 ||
          decide (pairKeyMat (n x) (cls x) p.1 p.2 ≤ pairKeyMat (n x) (cls x) q.1 q.2))
      encIn (encList (encPair encUnary encUnary)) := by
    refine ComputableInPolyTime.filterWithInput hall ?_
    let encQ := encPair encIn (encPair encUnary encUnary)
    have hpx : ComputableInPolyTime (fun q => q.2.1) encQ encUnary := by fun_prop
    have hpy : ComputableInPolyTime (fun q => q.2.2) encQ encUnary := by fun_prop
    have hpr := hpred.comp
      ((((by fun_prop : ComputableInPolyTime Prod.fst encQ encIn).prod hpx).prod hpy))
    have hall2 : ComputableInPolyTime
        (fun q : γ × (ℕ × ℕ) =>
          (allPairs (n q.1)).all fun r =>
            !pred q.1 r.1 r.2 ||
            decide (pairKeyMat (n q.1) (cls q.1) q.2.1 q.2.2 ≤
              pairKeyMat (n q.1) (cls q.1) r.1 r.2)) encQ encBool := by
      refine ComputableInPolyTime.allWithInput
        (hall.comp (by fun_prop : ComputableInPolyTime Prod.fst encQ encIn)) ?_
      let encR := encPair encQ (encPair encUnary encUnary)
      have rx : ComputableInPolyTime (fun r => r.1.1) encR encIn := by fun_prop
      have rpx : ComputableInPolyTime (fun r => r.1.2.1) encR encUnary := by fun_prop
      have rpy : ComputableInPolyTime (fun r => r.1.2.2) encR encUnary := by fun_prop
      have rqx : ComputableInPolyTime (fun r => r.2.1) encR encUnary := by fun_prop
      have rqy : ComputableInPolyTime (fun r => r.2.2) encR encUnary := by fun_prop
      have rn := hn.comp rx
      have rcls := hcls.comp rx
      have hnp := ComputableInPolyTime.bool_not.comp (hpred.comp ((rx.prod rqx).prod rqy))
      have hk1 := computableInPolyTime_pairKeyMat.comp (((rn.prod rcls).prod rpx).prod rpy)
      have hk2 := computableInPolyTime_pairKeyMat.comp (((rn.prod rcls).prod rqx).prod rqy)
      exact ComputableInPolyTime.bool_or.comp (hnp.prod (ComputableInPolyTime.unary_le' hk1 hk2))
    exact ComputableInPolyTime.bool_and.comp (hpr.prod hall2)
  exact ComputableInPolyTime.listHeadDWithInput hfilt (hn.prod hn)

/-- `pickNextPairMat` is computable in polynomial time. -/
public theorem computableInPolyTime_pickNextPairMat :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × List Bool => pickNextPairMat p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encUnary)) encBits) (encPair encUnary encUnary) := by
  unfold pickNextPairMat
  let encIn := encPair (encPair encUnary (encList encUnary)) encBits
  have hn : ComputableInPolyTime (fun p => p.1.1) encIn encUnary := by fun_prop
  have hcls : ComputableInPolyTime (fun p => p.1.2) encIn (encList encUnary) := by fun_prop
  let encQ := encPair (encPair encIn encUnary) encUnary
  have qn : ComputableInPolyTime (fun q => q.1.1.1.1) encQ encUnary := by fun_prop
  have qcls : ComputableInPolyTime (fun q => q.1.1.1.2) encQ (encList encUnary) := by fun_prop
  have qM : ComputableInPolyTime (fun q => q.1.1.2) encQ encBits := by fun_prop
  have qx : ComputableInPolyTime (fun q => q.1.2) encQ encUnary := by fun_prop
  have qy : ComputableInPolyTime (fun q => q.2) encQ encUnary := by fun_prop
  have hpar : ComputableInPolyTime
      (fun q => (q.1.2 != q.2) && (q.1.1.1.2.getD q.1.2 0 == q.1.1.1.2.getD q.2 0)) encQ encBool :=
    ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_not.comp (qx.beq qy)).prod
        ((ComputableInPolyTime.listGetDWithInput qcls qx 0).beq
          (ComputableInPolyTime.listGetDWithInput qcls qy 0)))
  have hpcxy := computableInPolyTime_pathChainPairMat.comp
    ((((qn.prod qcls).prod qM).prod qx).prod qy)
  have hpcyx := computableInPolyTime_pathChainPairMat.comp
    ((((qn.prod qcls).prod qM).prod qy).prod qx)
  have hp2 := computableInPolyTime_minKeyPairMat
    (pred := fun p x y => (x != y) && (p.1.2.getD x 0 == p.1.2.getD y 0) &&
      !matGet p.1.1 p.2 x y 1) hn hcls
    ((ComputableInPolyTime.bool_and.comp
      (hpar.prod (ComputableInPolyTime.bool_not.comp
        (computableInPolyTime_matGet qn qM qx qy (ComputableInPolyTime.const 1))))).of_enc_eq
      fun _ => congrArg encBool rfl)
  have hpU := computableInPolyTime_minKeyPairMat
    (pred := fun p x y => (x != y) && (p.1.2.getD x 0 == p.1.2.getD y 0) &&
      pathChainPairMat p.1.1 p.1.2 p.2 x y && !pathChainPairMat p.1.1 p.1.2 p.2 y x) hn hcls
    ((ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (hpar.prod hpcxy)).prod
        (ComputableInPolyTime.bool_not.comp hpcyx))).of_enc_eq
      fun _ => congrArg encBool rfl)
  have hpS := computableInPolyTime_minKeyPairMat
    (pred := fun p x y => (x != y) && (p.1.2.getD x 0 == p.1.2.getD y 0) &&
      pathChainPairMat p.1.1 p.1.2 p.2 x y && pathChainPairMat p.1.1 p.1.2 p.2 y x) hn hcls
    ((ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (hpar.prod hpcxy)).prod hpcyx)).of_enc_eq
      fun _ => congrArg encBool rfl)
  have hpP := computableInPolyTime_minKeyPairMat
    (pred := fun p x y => (x != y) && (p.1.2.getD x 0 == p.1.2.getD y 0)) hn hcls hpar
  have hfst : ComputableInPolyTime Prod.fst (encPair encUnary encUnary) encUnary := by fun_prop
  exact ((ComputableInPolyTime.unary_lt' (hfst.comp hp2) hn).ite hp2
    ((ComputableInPolyTime.unary_lt' (hfst.comp hpU) hn).ite hpU
      ((ComputableInPolyTime.unary_lt' (hfst.comp hpS) hn).ite hpS hpP))).of_enc_eq fun p => by
        simp only [Function.comp_apply, decide_eq_true_eq]

/-- `orientCls` is computable in polynomial time. -/
public theorem computableInPolyTime_orientCls :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ => orientCls p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encUnary)) encUnary) (encList encUnary) := by
  unfold orientCls
  let encIn := encPair (encPair encUnary (encList encUnary)) encUnary
  have hn : ComputableInPolyTime (fun p => p.1.1) encIn encUnary := by fun_prop
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' hn) ?_
  let encQ := encPair encIn encUnary
  have qcls : ComputableInPolyTime (fun q => q.1.1.2) encQ (encList encUnary) := by fun_prop
  have qx : ComputableInPolyTime (fun q => q.1.2) encQ encUnary := by fun_prop
  have qz : ComputableInPolyTime (fun q => q.2) encQ encUnary := by fun_prop
  have hcx := ComputableInPolyTime.listGetDWithInput qcls qx 0
  have hcz := ComputableInPolyTime.listGetDWithInput qcls qz 0
  have hite := (ComputableInPolyTime.unary_lt' hcz hcx).ite hcz
    ((qz.beq qx).ite hcx (ComputableInPolyTime.unary_add' hcz (ComputableInPolyTime.const 1)))
  refine hite.of_enc_eq fun q => ?_
  simp only [decide_eq_true_eq]

private theorem length_encList_orientCls_le (n : ℕ) (cls : List ℕ) (x : ℕ) :
    (encList encUnary (orientCls n cls x)).length ≤ (encList encUnary cls).length + 3 * n := by
  have hget_sum : ∀ m (l : List ℕ),
      ((List.range m).map fun z => 2 * l.getD z 0 + 1).sum ≤
        (encList encUnary l).length + m := by
    intro m
    induction m with
    | zero => intro l; simp
    | succ m ih =>
      intro l
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton]
      by_cases hm : m < l.length
      · have htake_eq : ∀ k (ls : List ℕ), k ≤ ls.length →
            ((List.range k).map fun z => 2 * ls.getD z 0 + 1).sum =
              (encList encUnary (ls.take k)).length := by
          intro k
          induction k with
          | zero => intro ls _; simp
          | succ k ihk =>
            intro ls hk
            rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
              List.sum_singleton, ihk ls (by omega), List.take_succ_eq_append_getElem (by omega),
              encList_append, List.length_append, encList_cons, encList_nil, List.append_nil,
              length_frame]
            simp only [List.getD, List.getElem?_eq_getElem (by omega : k < ls.length),
              Option.getD_some, encUnary_apply, List.length_replicate]
        have h1 := htake_eq (m + 1) l (by omega)
        have h2 : (encList encUnary (l.take (m + 1))).length ≤ (encList encUnary l).length :=
          length_encList_sublist encUnary (List.take_sublist _ _)
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton] at h1
        omega
      · have hget_m : l.getD m 0 = 0 := by
          rw [List.getD, List.getElem?_eq_none (by omega)]; rfl
        have := ih l
        rw [hget_m]; omega
  rw [length_encList]
  have hle_map : ((orientCls n cls x).map fun a => 2 * (encUnary a).length + 1).sum ≤
      ((List.range n).map fun z => 2 * (cls.getD z 0 + 1) + 1).sum := by
    unfold orientCls
    rw [List.map_map]
    have hpt : ∀ z ∈ List.range n,
        2 * (encUnary (if cls.getD z 0 < cls.getD x 0 then cls.getD z 0
          else if (z == x) = true then cls.getD x 0 else cls.getD z 0 + 1)).length + 1 ≤
        2 * (cls.getD z 0 + 1) + 1 := fun z _ => by
      simp only [encUnary_apply, List.length_replicate]
      split_ifs <;> omega
    have hsum_le : ∀ (l : List ℕ) (f1 f2 : ℕ → ℕ), (∀ z ∈ l, f1 z ≤ f2 z) →
        (l.map f1).sum ≤ (l.map f2).sum := by
      intro l f1 f2 h
      induction l with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        have := h hd (by simp)
        have := ih (fun z hz => h z (by simp [hz]))
        omega
    exact hsum_le (List.range n) _ _ hpt
  have hsplit : ((List.range n).map fun z => 2 * (cls.getD z 0 + 1) + 1).sum =
      ((List.range n).map fun z => 2 * cls.getD z 0 + 1).sum + 2 * n := by
    have : ∀ l : List ℕ, (l.map fun z => 2 * (cls.getD z 0 + 1) + 1).sum =
        (l.map fun z => 2 * cls.getD z 0 + 1).sum + 2 * l.length := fun l => by
      induction l with
      | nil => simp
      | cons hd tl ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
    simpa [List.length_range] using this (List.range n)
  have h3 := hget_sum n cls
  omega

/-- **Lemma `lem:Rpoly` (repaired, `main.tex:707`)**: The deterministic path-chain reduction
`rTotalMat` is computable in polynomial time (and agrees 1-to-1 with `rTotal` by
`poOfLayer_rTotalMat_eq`). -/
public theorem computableInPolyTime_rTotalMat :
    ComputableInPolyTime (fun p : (ℕ × List Bool) × List ℕ => rTotalMat p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encBits) (encList encUnary)) (encList encUnary) := by
  unfold rTotalMat
  let encIn := encPair (encPair encUnary encBits) (encList encUnary)
  have hn : ComputableInPolyTime (fun p => p.1.1) encIn encUnary := by fun_prop
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × List ℕ) × List ℕ => rTotalStepMat q.1.1.1 q.1.1.2 q.2)
      (encPair encIn (encList encUnary)) (encList encUnary) := by
    unfold rTotalStepMat
    let encQ := encPair encIn (encList encUnary)
    have qn : ComputableInPolyTime (fun q => q.1.1.1) encQ encUnary := by fun_prop
    have qM0 : ComputableInPolyTime (fun q => q.1.1.2) encQ encBits := by fun_prop
    have qcls : ComputableInPolyTime (fun q => q.2) encQ (encList encUnary) := by fun_prop
    have hM := computableInPolyTime_fourConsClosureMat.comp
      (qn.prod (computableInPolyTime_composePOMat.comp ((qn.prod qcls).prod qM0)))
    have hp := computableInPolyTime_pickNextPairMat.comp ((qn.prod qcls).prod hM)
    have hp1 : ComputableInPolyTime (fun q => (pickNextPairMat q.1.1.1 q.2
        (fourConsClosureMat q.1.1.1 (composePOMat q.1.1.1 q.2 q.1.1.2))).1) encQ encUnary :=
      (by fun_prop : ComputableInPolyTime Prod.fst (encPair encUnary encUnary) encUnary).comp hp
    exact ((ComputableInPolyTime.unary_lt' hp1 qn).ite
      (computableInPolyTime_orientCls.comp ((qn.prod qcls).prod hp1)) qcls).of_enc_eq fun q => by
        simp only [Function.comp_apply, decide_eq_true_eq]
  have hgrowth : ComputableInPolyTime (fun p => 3 * p.1.1) encIn encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hn
  refine ComputableInPolyTime.iterateWithInput_of_bounded_growth
    (encIn := encIn) (encState := encList encUnary) hn
    (by fun_prop : ComputableInPolyTime Prod.snd encIn (encList encUnary)) hstep
    (growth := fun p => 3 * p.1.1) ⟨hgrowth.polyBounded, fun p cls => by
      unfold rTotalStepMat
      dsimp only
      split_ifs
      · exact length_encList_orientCls_le p.1.1 cls _
      · omega⟩

end Papers.arxiv_2305_15917
