module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toniann Pitassi, Morgan Shirley, and Adi
   Shraibman, "The Strength of Equality Oracles in Communication", lipics-itcs-2023-89, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2023.89. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_89.Blocky
public import Papers.lipics_itcs_2023_89.EqualityChar
public import Papers.lipics_itcs_2023_89.EqSim
import Cslib.Probability.PMF
import CslibFrontier.Computability.Communication.Amplification
import CslibFrontier.Computability.Communication.Rectangle
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.Shearer
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Sink-XOR, Chattopadhyay–Mande–Sherif Lower Bound, and Theorem 4

This module formalizes Section 4.1 of Pitassi–Shirley–Shraibman (ITCS 2023):

* **Definition 25** (`sink`, `sinkXor`, `sinkXorFamily`): the complete-graph tournament sink
  function and its XOR-lifted two-party communication problem `SINK ∘ XOR`.
* **Lemma 26** (`lemma26_uEqComplexity_sinkXor_le`): `U·EQ^{cc}(SINK ∘ XOR) ≤ ⌈log₂ m⌉ + 1`,
  placing `sinkXorFamily ∈ ClassUEQcc = ClassUPEQcc`.
* **Chattopadhyay–Mande–Sherif lower bound** (`coMaComplexity_sinkXor_ge`): unconditional proof
  via 2-cover Shearer's lemma, Pinsker's inequality, and star-intersection that
  `coMaComplexity (sinkXor m) = Ω(√m)`, hence `sinkXorFamily ∉ ClasscoMAcc`.
* **Theorem 4** (`theorem4_not_classUPEQcc_subset_classcoMAcc`,
  `theorem4_classPEQcc_ne_classUPEQcc`, `theorem4_classUPEQcc_ne_classcoUPEQcc`):
  `UP^{EQcc} ⊄ coMA^{cc}`, `P^{EQcc} ≠ UP^{EQcc}`, and `UP^{EQcc} ≠ coUP^{EQcc}`.
-/

public section

namespace Papers.lipics_itcs_2023_89

open Cslib Cslib.Communication Cslib.Probability

section SinkXorDef

/-- Number of unordered pairs of vertices in `K_m` equals `m.choose 2`. -/
theorem card_orderedPairs (m : ℕ) :
    Fintype.card {p : Fin m × Fin m // p.1 < p.2} = m.choose 2 := by
  classical
  induction m with
  | zero => simp
  | succ m ih =>
      let e : {p : Fin (m + 1) × Fin (m + 1) // p.1 < p.2} ≃
          Fin m ⊕ {p : Fin m × Fin m // p.1 < p.2} :=
        { toFun := fun p =>
            if h : p.1.2 = Fin.last m then
              Sum.inl ⟨p.1.1.1, by
                have hp := p.2
                rw [h] at hp
                exact hp⟩
            else
              Sum.inr ⟨(⟨p.1.1.1, by
                  have hlt : p.1.2 < Fin.last m :=
                    lt_of_le_of_ne (Fin.le_last _) h
                  exact (p.2.trans hlt)⟩,
                ⟨p.1.2.1, lt_of_le_of_ne (Fin.le_last _) (fun heq => h (Fin.ext heq))⟩), p.2⟩
          invFun := fun s =>
            match s with
            | Sum.inl i => ⟨(i.castSucc, Fin.last m), Fin.castSucc_lt_last i⟩
            | Sum.inr p => ⟨(p.1.1.castSucc, p.1.2.castSucc), p.2⟩
          left_inv := fun p => by
            apply Subtype.ext
            apply Prod.ext
            · by_cases h : p.1.2 = Fin.last m <;> simp [h]
            · by_cases h : p.1.2 = Fin.last m <;> simp [h]
          right_inv := fun s => by
            cases s with
            | inl i => simp
            | inr p =>
                have hne : p.1.2.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last p.1.2).ne
                simp [hne] }
      have hc := Fintype.card_congr e
      rw [Fintype.card_sum, Fintype.card_fin, ih] at hc
      have hch : (m + 1).choose 2 = m + m.choose 2 := by
        rw [Nat.choose_succ_succ m 1, Nat.choose_one_right]
      exact hc.trans hch.symm

/-- Canonical indexing of edges of the complete graph `K_m` by `Fin (m.choose 2)`. -/
noncomputable def edgeEquiv (m : ℕ) :
    {p : Fin m × Fin m // p.1 < p.2} ≃ Fin (m.choose 2) :=
  Fintype.equivFinOfCardEq (card_orderedPairs m)

/-- Orientation `u → v` encoded by bitstring `z : BitString (m.choose 2)`. -/
noncomputable def hasEdge (m : ℕ) (z : BitString (m.choose 2)) (u v : Fin m) : Bool :=
  if h : u < v then z (edgeEquiv m ⟨(u, v), h⟩)
  else if h' : v < u then !z (edgeEquiv m ⟨(v, u), h'⟩)
  else false

private theorem hasEdge_antisymm {m : ℕ} (z : BitString (m.choose 2)) {u v : Fin m}
    (huv : u ≠ v) : hasEdge m z u v = !hasEdge m z v u := by
  rcases lt_trichotomy u v with h | h | h
  · have hnv : ¬(v < u) := not_lt.mpr h.le
    simp [hasEdge, h, hnv]
  · exact absurd h huv
  · have hnu : ¬(u < v) := not_lt.mpr h.le
    simp [hasEdge, h, hnu]

/-- Predicate (as a `Bool`) that `v` is a sink in the tournament `z` on `K_m`. -/
noncomputable def isSink (m : ℕ) (z : BitString (m.choose 2)) (v : Fin m) : Bool :=
  by classical exact decide (∀ u : Fin m, u ≠ v → hasEdge m z u v = true)

/-- A tournament on a complete graph has at most one sink. -/
theorem isSink_unique {m : ℕ} {z : BitString (m.choose 2)} {v₁ v₂ : Fin m}
    (h1 : isSink m z v₁ = true) (h2 : isSink m z v₂ = true) : v₁ = v₂ := by
  by_contra hne
  classical
  simp only [isSink, decide_eq_true_eq] at h1 h2
  have e1 := h1 v₂ (Ne.symm hne)
  have e2 := h2 v₁ hne
  rw [hasEdge_antisymm z (Ne.symm hne), e2] at e1
  simp at e1

/-- **Definition 25 (`SINK`)**: outputs `true` iff the tournament `z` on `m` vertices has a sink. -/
noncomputable def sink (m : ℕ) (z : BitString (m.choose 2)) : Bool :=
  by classical exact decide (∃ v : Fin m, isSink m z v = true)

/-- **Definition 25 (`SINK ∘ XOR`)**: Alice holds `x`, Bob holds `y` in `{0, 1}^{m choose 2}`,
and they output `sink m (x ⊕ y)`. -/
noncomputable def sinkXor (m : ℕ) (x y : BitString (m.choose 2)) : Bool :=
  sink m (fun e => xor (x e) (y e))

/-- The transitive tournament `(fun _ => true, fun _ => false)` has sink `m - 1` when `0 < m`. -/
theorem sinkXor_true_false_eq_true (m : ℕ) (hm : 0 < m) :
    sinkXor m (fun _ => true) (fun _ => false) = true := by
  classical
  simp only [sinkXor, sink, decide_eq_true_eq]
  refine ⟨⟨m - 1, Nat.sub_lt hm one_pos⟩, ?_⟩
  simp only [isSink, decide_eq_true_eq]
  intro u huv
  have hu : u < ⟨m - 1, Nat.sub_lt hm one_pos⟩ :=
    Nat.lt_of_le_of_ne (Nat.le_pred_of_lt u.isLt) (fun h => huv (Fin.ext h))
  simp [hasEdge, hu]

/-- Edges of `K_m` incident to vertex `v`. -/
noncomputable def incidentEdges (m : ℕ) (v : Fin m) : Finset (Fin (m.choose 2)) :=
  Finset.univ.filter fun e =>
    ((edgeEquiv m).symm e).1.1 = v ∨ ((edgeEquiv m).symm e).1.2 = v

private theorem card_incidentEdges (m : ℕ) (v : Fin m) :
    (incidentEdges m v).card = m - 1 := by
  classical
  have heq : (incidentEdges m v).card = (Finset.univ.erase v : Finset (Fin m)).card := by
    refine Finset.card_bij
      (fun e _ =>
        if ((edgeEquiv m).symm e).1.1 = v then ((edgeEquiv m).symm e).1.2
        else ((edgeEquiv m).symm e).1.1)
      (fun e he => by
        have hlt := ((edgeEquiv m).symm e).2
        simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
        rw [Finset.mem_erase]
        split_ifs with h1
        · exact ⟨h1 ▸ hlt.ne', Finset.mem_univ _⟩
        · exact ⟨he.resolve_left h1 ▸ hlt.ne, Finset.mem_univ _⟩)
      (fun e₁ he₁ e₂ he₂ h => by
        simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
        have heq_pairs : ((edgeEquiv m).symm e₁).1 = ((edgeEquiv m).symm e₂).1 := by
          by_cases h1 : ((edgeEquiv m).symm e₁).1.1 = v <;>
            by_cases h2 : ((edgeEquiv m).symm e₂).1.1 = v
          · simp only [h1, ↓reduceIte, h2] at h
            exact Prod.ext (h1.trans h2.symm) h
          · simp only [h1, ↓reduceIte, h2] at h
            exfalso
            have hv := he₂.resolve_left h2
            have h1_lt : v < ((edgeEquiv m).symm e₁).1.2 := h1 ▸ ((edgeEquiv m).symm e₁).2
            have h2_lt : ((edgeEquiv m).symm e₂).1.1 < v := hv ▸ ((edgeEquiv m).symm e₂).2
            exact lt_asymm h1_lt (h ▸ h2_lt)
          · simp only [h1, ↓reduceIte, h2] at h
            exfalso
            have hv := he₁.resolve_left h1
            have h1_lt : ((edgeEquiv m).symm e₁).1.1 < v := hv ▸ ((edgeEquiv m).symm e₁).2
            have h2_lt : v < ((edgeEquiv m).symm e₂).1.2 := h2 ▸ ((edgeEquiv m).symm e₂).2
            exact lt_asymm h1_lt (h ▸ h2_lt)
          · simp only [h1, ↓reduceIte, h2] at h
            exact Prod.ext h ((he₁.resolve_left h1).trans (he₂.resolve_left h2).symm)
        exact (edgeEquiv m).symm.injective (Subtype.ext heq_pairs))
      (fun u hu => by
        obtain ⟨hne, _⟩ := Finset.mem_erase.mp hu
        rcases lt_trichotomy u v with huv | rfl | huv
        · let e := edgeEquiv m ⟨(u, v), huv⟩
          have hs : (edgeEquiv m).symm e = ⟨(u, v), huv⟩ := Equiv.symm_apply_apply _ _
          have hm : e ∈ incidentEdges m v := by
            simp [incidentEdges, hs]
          refine ⟨e, hm, ?_⟩
          simp [hs, hne]
        · exact absurd rfl hne
        · let e := edgeEquiv m ⟨(v, u), huv⟩
          have hs : (edgeEquiv m).symm e = ⟨(v, u), huv⟩ := Equiv.symm_apply_apply _ _
          have hm : e ∈ incidentEdges m v := by
            simp [incidentEdges, hs]
          refine ⟨e, hm, ?_⟩
          simp [hs])
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]

/-- Required bit values on `incidentEdges m v` for `v` to be a sink. -/
noncomputable def sinkTarget (m : ℕ) (v : Fin m) : ↥(incidentEdges m v) → Bool :=
  fun e => decide (((edgeEquiv m).symm e.1).1.2 = v)

private theorem isSink_iff_restrict_eq {m : ℕ} (z : BitString (m.choose 2)) (v : Fin m) :
    isSink m z v = true ↔ (incidentEdges m v).restrict z = sinkTarget m v := by
  classical
  simp only [isSink, decide_eq_true_eq, funext_iff, sinkTarget]
  change (∀ u : Fin m, u ≠ v → hasEdge m z u v = true) ↔
    ∀ x : ↥(incidentEdges m v), z x.1 = decide (((edgeEquiv m).symm x.1).1.2 = v)
  constructor
  · intro h e
    have he := Finset.mem_filter.mp e.2
    have hlt := ((edgeEquiv m).symm e.1).2
    set p := ((edgeEquiv m).symm e.1).1
    rcases he.2 with h1 | h2
    · have hne : p.2 ≠ v := h1 ▸ hlt.ne'
      have hed := h p.2 hne
      have hnv : ¬(p.2 < v) := by rw [← h1]; exact not_lt.mpr hlt.le
      have hv_lt : v < p.2 := h1 ▸ hlt
      have hb : !z (edgeEquiv m ⟨(v, p.2), hv_lt⟩) = true := by
        simpa [hasEdge, hnv, hv_lt] using hed
      have hpe : edgeEquiv m ⟨(v, p.2), hv_lt⟩ = e.1 := by
        have hpair : (⟨(v, p.2), hv_lt⟩ : {q : Fin m × Fin m // q.1 < q.2}) =
            (edgeEquiv m).symm e.1 := Subtype.ext (Prod.ext h1.symm rfl)
        rw [hpair, Equiv.apply_symm_apply]
      rw [hpe] at hb
      simp only [Bool.not_eq_true'] at hb
      simpa [p, hne] using hb
    · have hne : p.1 ≠ v := h2 ▸ hlt.ne
      have hed := h p.1 hne
      have h_lt : p.1 < v := h2 ▸ hlt
      have hb : z (edgeEquiv m ⟨(p.1, v), h_lt⟩) = true := by
        simpa [hasEdge, h_lt] using hed
      have hpe : edgeEquiv m ⟨(p.1, v), h_lt⟩ = e.1 := by
        have hpair : (⟨(p.1, v), h_lt⟩ : {q : Fin m × Fin m // q.1 < q.2}) =
            (edgeEquiv m).symm e.1 := Subtype.ext (Prod.ext rfl h2.symm)
        rw [hpair, Equiv.apply_symm_apply]
      rw [hpe] at hb
      simp [hb, h2]
  · intro h u huv
    rcases lt_trichotomy u v with huv_lt | rfl | hv_lt
    · let e := edgeEquiv m ⟨(u, v), huv_lt⟩
      have hs : (edgeEquiv m).symm e = ⟨(u, v), huv_lt⟩ := Equiv.symm_apply_apply _ _
      have hm : e ∈ incidentEdges m v := by
        simp [incidentEdges, hs]
      have hbit := h ⟨e, hm⟩
      simp only [hs, decide_true] at hbit
      have hz : z (edgeEquiv m ⟨(u, v), huv_lt⟩) = true := hbit
      simp [hasEdge, huv_lt, hz]
    · exact absurd rfl huv
    · let e := edgeEquiv m ⟨(v, u), hv_lt⟩
      have hs : (edgeEquiv m).symm e = ⟨(v, u), hv_lt⟩ := Equiv.symm_apply_apply _ _
      have hm : e ∈ incidentEdges m v := by
        simp [incidentEdges, hs]
      have hbit := h ⟨e, hm⟩
      simp only [hs] at hbit
      have hz : z (edgeEquiv m ⟨(v, u), hv_lt⟩) = false := by simpa [huv] using hbit
      have hnuv : ¬(u < v) := not_lt.mpr hv_lt.le
      simp [hasEdge, hnuv, hv_lt, hz]

/-- **Lemma 26**: `U·EQ^{cc}(SINK ∘ XOR) ≤ ⌈log₂ m⌉ + 1`. -/
theorem lemma26_uEqComplexity_sinkXor_le (m : ℕ) :
    uEqComplexity (sinkXor m) ≤ ((Nat.clog 2 m + 1 : ℕ) : ℕ∞) := by
  classical
  let wBits := Nat.clog 2 m
  let X := BitString (m.choose 2)
  let vOf (w : BitString wBits) : Option (Fin m) :=
    let idx := (BitString.equivFin wBits w).1
    if h : idx < m then some ⟨idx, h⟩ else none
  let maskAlice (v : Fin m) (x : X) : X := fun e =>
    if h : e ∈ incidentEdges m v then xor (x e) (sinkTarget m v ⟨e, h⟩) else false
  let maskBob (v : Fin m) (y : X) : X := fun e =>
    if e ∈ incidentEdges m v then y e else false
  let π : ManyOneEqProtocol X X :=
    { witnessBits := wBits
      fX := fun w x => match vOf w with
        | some v => some (Sum.inl (maskAlice v x))
        | none => none
      fY := fun w y => match vOf w with
        | some v => some (Sum.inl (maskBob v y))
        | none => some (Sum.inr y) }
  have hmatch (v : Fin m) (x y : X) :
      maskAlice v x = maskBob v y ↔ isSink m (fun e => xor (x e) (y e)) v = true := by
    rw [isSink_iff_restrict_eq, funext_iff, funext_iff]
    constructor
    · intro h ⟨e, he⟩
      have heq := h e
      simp only [maskAlice, maskBob, he, ↓reduceDIte, ↓reduceIte] at heq
      change xor (x e) (y e) = sinkTarget m v ⟨e, he⟩
      cases hx : x e <;> cases hy : y e <;> cases ht : sinkTarget m v ⟨e, he⟩ <;>
        simp_all [Bool.xor]
    · intro h e
      by_cases he : e ∈ incidentEdges m v
      · have heq : xor (x e) (y e) = sinkTarget m v ⟨e, he⟩ := h ⟨e, he⟩
        simp only [maskAlice, maskBob, he, ↓reduceDIte, ↓reduceIte]
        cases hx : x e <;> cases hy : y e <;> cases ht : sinkTarget m v ⟨e, he⟩ <;>
          simp_all [Bool.xor]
      · simp [maskAlice, maskBob, he]
  have hf_eq (w : BitString wBits) (x y : X) :
      π.fX w x = π.fY w y ↔ ∃ v, vOf w = some v ∧ isSink m (fun e => xor (x e) (y e)) v = true := by
    dsimp only [π]
    cases hv : vOf w with
    | none => simp
    | some v =>
        simp only [Option.some.injEq, Sum.inl.injEq, exists_eq_left']
        exact hmatch v x y
  have hrun : π.run = sinkXor m := by
    ext x y
    rw [Bool.eq_iff_iff, π.run_eq_true_iff]
    simp only [sinkXor, sink, decide_eq_true_eq]
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨v, _, hsink⟩ := (hf_eq w x y).mp hw
      exact ⟨v, hsink⟩
    · rintro ⟨v, hsink⟩
      have hm_le : m ≤ 2 ^ wBits := Nat.le_pow_clog one_lt_two m
      let idx : Fin (2 ^ wBits) := ⟨v.1, v.isLt.trans_le hm_le⟩
      let w : BitString wBits := (BitString.equivFin wBits).symm idx
      have hv : vOf w = some v := by
        simp only [vOf, w, Equiv.apply_symm_apply]
        simp [idx, v.isLt]
      exact ⟨w, (hf_eq w x y).mpr ⟨v, hv, hsink⟩⟩
  have hunamb : π.IsUnambiguous := by
    intro w₁ w₂ x y h1 h2
    obtain ⟨v₁, hv1, hs1⟩ := (hf_eq w₁ x y).mp h1
    obtain ⟨v₂, hv2, hs2⟩ := (hf_eq w₂ x y).mp h2
    have hv_eq : v₁ = v₂ := isSink_unique hs1 hs2
    subst hv_eq
    have hinj : (BitString.equivFin wBits w₁).1 = (BitString.equivFin wBits w₂).1 := by
      dsimp only [vOf] at hv1 hv2
      split_ifs at hv1
      split_ifs at hv2
      simp only [Option.some.injEq] at hv1 hv2
      exact (congrArg Fin.val hv1).trans (congrArg Fin.val hv2).symm
    exact (BitString.equivFin wBits).injective (Fin.ext hinj)
  exact iInf_le (fun π' : {π' : ManyOneEqProtocol X X // π'.IsUnambiguous ∧ π'.run = sinkXor m} =>
    (π'.1.cost : ℕ∞)) ⟨π, hunamb, hrun⟩

/-- Maximum complete-graph vertex count `m` such that `m.choose 2 ≤ n`. -/
def maxTourneyVertices (n : ℕ) : ℕ :=
  Nat.findGreatest (fun m => m.choose 2 ≤ n) (n + 2)

private theorem maxTourneyVertices_choose_le (n : ℕ) :
    (maxTourneyVertices n).choose 2 ≤ n :=
  Nat.findGreatest_spec (P := fun m => m.choose 2 ≤ n) (m := 0) (n := n + 2)
    (Nat.zero_le _) (by simp)

private theorem lt_maxTourneyVertices_succ_choose (n : ℕ) :
    n < (maxTourneyVertices n + 1).choose 2 := by
  have hle : maxTourneyVertices n ≤ n + 2 := Nat.findGreatest_le _
  have hlt : maxTourneyVertices n < n + 2 := by
    refine lt_of_le_of_ne hle fun heq => ?_
    have hc := maxTourneyVertices_choose_le n
    rw [heq] at hc
    have hmul : (n + 1) * 2 ≤ (n + 2) * (n + 1) := by nlinarith
    have hge : n + 1 ≤ (n + 2) * (n + 1) / 2 := (Nat.le_div_iff_mul_le (by omega)).mpr hmul
    have hsub : n + 2 - 1 = n + 1 := by omega
    rw [Nat.choose_two_right, hsub] at hc
    omega
  by_contra hnot
  push Not at hnot
  have hk := Nat.le_findGreatest (P := fun m => m.choose 2 ≤ n) hlt hnot
  change maxTourneyVertices n + 1 ≤ maxTourneyVertices n at hk
  omega

/-- Total `CommProblemFamily` encoding `sinkXor (maxTourneyVertices n)` on `n`-bit inputs. -/
noncomputable def sinkXorFamily : CommProblemFamily :=
  fun n x y =>
    let m := maxTourneyVertices n
    sinkXor m
      (fun e => x ⟨e.1, e.isLt.trans_le (maxTourneyVertices_choose_le n)⟩)
      (fun e => y ⟨e.1, e.isLt.trans_le (maxTourneyVertices_choose_le n)⟩)

private theorem uEqComplexity_comap_le {X Y X' Y' : Type*} [Finite X] [Finite Y]
    [Finite X'] [Finite Y'] (F : X → Y → Bool) (a : X' → X) (b : Y' → Y) :
    uEqComplexity (fun x' y' => F (a x') (b y')) ≤ uEqComplexity F := by
  rw [lemma24_uEqComplexity_eq_clog_blockyPartitionNum,
    lemma24_uEqComplexity_eq_clog_blockyPartitionNum]
  have hpart : blockyPartitionNum (fun x' y' => F (a x') (b y')) ≤ blockyPartitionNum F :=
    blockyPartitionNum_comap_le F a b
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp (blockyPartitionNum_lt_top F).ne
  obtain ⟨r', hr'⟩ := ENat.ne_top_iff_exists.mp
    (blockyPartitionNum_lt_top (fun x' y' => F (a x') (b y'))).ne
  rw [← hr, ← hr'] at hpart ⊢
  have hle : r' ≤ r := Nat.cast_le.mp hpart
  exact_mod_cast Nat.succ_le_succ (Nat.clog_mono_right 2 hle)

/-- `sinkXorFamily ∈ ClassUEQcc`. -/
theorem sinkXorFamily_mem_classUEQcc : sinkXorFamily ∈ ClassUEQcc := by
  refine ⟨2, 1, fun n => ?_⟩
  let m := maxTourneyVertices n
  let restr : BitString n → BitString (m.choose 2) :=
    fun x e => x ⟨e.1, e.isLt.trans_le (maxTourneyVertices_choose_le n)⟩
  have hsf : sinkXorFamily n = fun x y => sinkXor m (restr x) (restr y) := rfl
  have h1 : uEqComplexity (sinkXorFamily n) ≤ uEqComplexity (sinkXor m) := by
    rw [hsf]
    exact uEqComplexity_comap_le (sinkXor m) restr restr
  refine h1.trans ((lemma26_uEqComplexity_sinkXor_le m).trans ?_)
  have hm_le : m ≤ n + 2 := Nat.findGreatest_le _
  have hclog : Nat.clog 2 m ≤ Nat.clog 2 (n + 2) := Nat.clog_mono_right 2 hm_le
  have hc1 : 1 ≤ Nat.clog 2 (n + 2) := Nat.clog_pos one_lt_two (by omega)
  have hnat : Nat.clog 2 m + 1 ≤ 2 * (Nat.clog 2 (n + 2)) ^ 1 := by
    simp only [pow_one]
    omega
  exact_mod_cast hnat

/-- `sinkXorFamily ∈ ClassUPEQcc`. -/
theorem sinkXorFamily_mem_classUPEQcc : sinkXorFamily ∈ ClassUPEQcc :=
  corollary3_classUPEQcc_eq_classUEQcc ▸ sinkXorFamily_mem_classUEQcc

end SinkXorDef

section SinkXorLowerBound

open scoped Cslib.Probability.PMF

private theorem shearer_two_cover (m : ℕ) (P : PMF (BitString (m.choose 2))) :
    2 * Cslib.Probability.PMF.entropy P ≤
      ∑ v : Fin m, Cslib.Probability.PMF.entropy (P.map (incidentEdges m v).restrict) := by
  classical
  refine Cslib.Probability.PMF.mul_entropy_le_sum_entropy_map_restrict P (incidentEdges m)
    (k := 2) fun e => ?_
  set p := ((edgeEquiv m).symm e).1
  have hp : p.1 < p.2 := ((edgeEquiv m).symm e).2
  have hset : Finset.univ.filter (fun v : Fin m => e ∈ incidentEdges m v) = {p.1, p.2} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, incidentEdges]
    exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩
  rw [hset, Finset.card_pair hp.ne]

private theorem star_intersection_dist_bound {T : Type*} [Fintype T] [Nonempty T]
    (p q : PMF T) (flip : T ≃ T)
    (hp : 2 * dist p (PMF.uniformOfFintype T) ≤ (1 : ℝ) / 8)
    (hq : 2 * dist q (PMF.uniformOfFintype T) ≤ (1 : ℝ) / 8) :
    1 / (8 * (Fintype.card T : ℝ)) ≤
      ∑ s : T, (p s).toReal * (q (flip s)).toReal := by
  classical
  let M : ℕ := Fintype.card T
  let U := PMF.uniformOfFintype T
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Fintype.card_pos (α := T)
  let HA : Finset T := Finset.univ.filter fun s => 1 / (2 * (M : ℝ)) ≤ (p s).toReal
  let HB₀ : Finset T := Finset.univ.filter fun t => 1 / (2 * (M : ℝ)) ≤ (q t).toReal
  let HB : Finset T := Finset.univ.filter fun s => flip s ∈ HB₀
  have hcompl_le (r : PMF T) (hr : 2 * dist r U ≤ (1 : ℝ) / 8) :
      ((Finset.univ \ (Finset.univ.filter fun s => 1 / (2 * (M : ℝ)) ≤ (r s).toReal)).card : ℝ) ≤
        (M : ℝ) / 4 := by
    let H := Finset.univ.filter fun s => 1 / (2 * (M : ℝ)) ≤ (r s).toReal
    have hlow (s : T) (hs : s ∈ Finset.univ \ H) :
        1 / (2 * (M : ℝ)) ≤ |(r s).toReal - (U s).toReal| := by
      have hs' : ¬(1 / (2 * (M : ℝ)) ≤ (r s).toReal) := by
        simpa [H, Finset.mem_sdiff, Finset.mem_filter] using hs
      have hrlt : (r s).toReal < 1 / (2 * (M : ℝ)) := lt_of_not_ge hs'
      have hUs : (U s).toReal = 1 / (M : ℝ) := by
        simp [U, PMF.uniformOfFintype_apply, M]
      have hdiff : 1 / (2 * (M : ℝ)) ≤ (U s).toReal - (r s).toReal := by
        rw [hUs]
        have : 1 / (M : ℝ) - 1 / (2 * (M : ℝ)) = 1 / (2 * (M : ℝ)) := by field_simp; ring
        linarith
      exact (hdiff.trans (le_abs_self _)).trans (by rw [abs_sub_comm])
    have hsum : ((Finset.univ \ H).card : ℝ) * (1 / (2 * (M : ℝ))) ≤ 2 * dist r U := by
      calc ((Finset.univ \ H).card : ℝ) * (1 / (2 * (M : ℝ)))
          = ∑ _s ∈ Finset.univ \ H, 1 / (2 * (M : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ s ∈ Finset.univ \ H, |(r s).toReal - (U s).toReal| :=
              Finset.sum_le_sum fun s hs => hlow s hs
        _ ≤ ∑ s : T, |(r s).toReal - (U s).toReal| :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
        _ = 2 * dist r U := by rw [Cslib.Probability.PMF.dist_eq]; ring
    have hmul : ((Finset.univ \ H).card : ℝ) * (1 / (2 * (M : ℝ))) ≤ 1 / 8 := hsum.trans hr
    rw [mul_one_div, div_le_iff₀ (by positivity)] at hmul
    linarith
  have hHA_ge : (3 / 4 : ℝ) * (M : ℝ) ≤ (HA.card : ℝ) := by
    have hsub := Finset.card_sdiff_add_card_inter (Finset.univ : Finset T) HA
    have hint : Finset.univ ∩ HA = HA := Finset.univ_inter HA
    rw [hint, Finset.card_univ] at hsub
    have hr : ((Finset.univ \ HA).card : ℝ) + (HA.card : ℝ) = (M : ℝ) := by exact_mod_cast hsub
    linarith [hcompl_le p hp]
  have hHB₀_ge : (3 / 4 : ℝ) * (M : ℝ) ≤ (HB₀.card : ℝ) := by
    have hsub := Finset.card_sdiff_add_card_inter (Finset.univ : Finset T) HB₀
    have hint : Finset.univ ∩ HB₀ = HB₀ := Finset.univ_inter HB₀
    rw [hint, Finset.card_univ] at hsub
    have hr : ((Finset.univ \ HB₀).card : ℝ) + (HB₀.card : ℝ) = (M : ℝ) := by exact_mod_cast hsub
    linarith [hcompl_le q hq]
  have hHB_eq : HB.card = HB₀.card := by
    refine Finset.card_bij (fun s _ => flip s)
      (fun s hs => (Finset.mem_filter.mp hs).2)
      (fun _ _ _ _ h => flip.injective h)
      (fun t ht => ⟨flip.symm t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using ht⟩,
        flip.apply_symm_apply t⟩)
  have hHB_ge : (3 / 4 : ℝ) * (M : ℝ) ≤ (HB.card : ℝ) := by rw [hHB_eq]; exact hHB₀_ge
  have hinter_ge : (M : ℝ) / 2 ≤ ((HA ∩ HB).card : ℝ) := by
    have huc := Finset.card_union_add_card_inter HA HB
    have hu_le' : ((HA ∪ HB).card : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (Finset.card_le_univ (HA ∪ HB) : (HA ∪ HB).card ≤ Fintype.card T)
    have huc_r : ((HA ∪ HB).card : ℝ) + ((HA ∩ HB).card : ℝ) = (HA.card : ℝ) + (HB.card : ℝ) := by
      exact_mod_cast huc
    linarith
  have hterm (s : T) (hs : s ∈ HA ∩ HB) :
      1 / (4 * (M : ℝ) ^ 2) ≤ (p s).toReal * (q (flip s)).toReal := by
    obtain ⟨hA, hB⟩ := Finset.mem_inter.mp hs
    have hp_s : 1 / (2 * (M : ℝ)) ≤ (p s).toReal := (Finset.mem_filter.mp hA).2
    have hq_s : 1 / (2 * (M : ℝ)) ≤ (q (flip s)).toReal :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hB).2).2
    have hmul := mul_le_mul hp_s hq_s (by positivity) ENNReal.toReal_nonneg
    refine le_trans ?_ hmul
    apply le_of_eq
    field_simp
    ring
  calc 1 / (8 * (M : ℝ))
      = ((M : ℝ) / 2) * (1 / (4 * (M : ℝ) ^ 2)) := by field_simp; ring
    _ ≤ ((HA ∩ HB).card : ℝ) * (1 / (4 * (M : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right hinter_ge (by positivity)
    _ = ∑ _s ∈ HA ∩ HB, 1 / (4 * (M : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ s ∈ HA ∩ HB, (p s).toReal * (q (flip s)).toReal :=
          Finset.sum_le_sum fun s hs => hterm s hs
    _ ≤ ∑ s : T, (p s).toReal * (q (flip s)).toReal :=
          Finset.sum_le_univ_sum_of_nonneg fun _ =>
            mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

private noncomputable def klToUnif {T : Type*} [Fintype T] [Nonempty T] (P : PMF T) : ℝ :=
  let _ : MeasurableSpace T := ⊤
  (InformationTheory.klDiv P.toMeasure (PMF.uniformOfFintype T).toMeasure).toReal

private theorem klToUnif_nonneg {T : Type*} [Fintype T] [Nonempty T] (P : PMF T) :
    0 ≤ klToUnif P := by
  dsimp only [klToUnif]
  exact ENNReal.toReal_nonneg

private theorem entropy_eq_sub_klToUnif {T : Type*} [Fintype T] [Nonempty T] (P : PMF T) :
    Cslib.Probability.PMF.entropy P =
      Real.logb 2 (Fintype.card T) - klToUnif P / Real.log 2 := by
  let _ : MeasurableSpace T := ⊤
  have _ : MeasurableSingletonClass T := ⟨fun _ => trivial⟩
  exact Cslib.Probability.PMF.entropy_eq_logb_card_sub_klDiv P

private theorem two_mul_dist_le_of_klToUnif {T : Type*} [Fintype T] [Nonempty T]
    (P : PMF T) (hkl : klToUnif P ≤ (1 : ℝ) / 256) :
    2 * dist P (PMF.uniformOfFintype T) ≤ (1 : ℝ) / 8 := by
  let _ : MeasurableSpace T := ⊤
  have _ : MeasurableSingletonClass T := ⟨fun _ => trivial⟩
  have hpin := Cslib.Probability.PMF.dist_le_sqrt_toReal_klDiv_div_two
    (p := P) (q := PMF.uniformOfFintype T)
    fun s _ => by simp [PMF.mem_support_iff]
  have hrt : Real.sqrt (klToUnif P / 2) ≤ 1 / 16 := by
    calc Real.sqrt (klToUnif P / 2) ≤ Real.sqrt ((1 / 16 : ℝ) ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          linarith
      _ = 1 / 16 := Real.sqrt_sq (by norm_num)
  dsimp only [klToUnif] at hrt
  linarith

private theorem sinkXor_good_vertex_bound {m : ℕ} {A B : Finset (BitString (m.choose 2))}
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty) (v : Fin m)
    (hklA : klToUnif ((PMF.uniformOfFinset A hA_ne).map (incidentEdges m v).restrict) ≤
      (1 : ℝ) / 256)
    (hklB : klToUnif ((PMF.uniformOfFinset B hB_ne).map (incidentEdges m v).restrict) ≤
      (1 : ℝ) / 256) :
    1 / (8 * (2 : ℝ) ^ (m - 1)) * ((A.card : ℝ) * (B.card : ℝ)) ≤
      (((A ×ˢ B).filter fun q =>
        isSink m (fun e => xor (q.1 e) (q.2 e)) v = true).card : ℝ) := by
  classical
  let PA := PMF.uniformOfFinset A hA_ne
  let PB := PMF.uniformOfFinset B hB_ne
  let pV := PA.map (incidentEdges m v).restrict
  let qV := PB.map (incidentEdges m v).restrict
  have _ : Nonempty (∀ i : ↥(incidentEdges m v), Bool) := ⟨fun _ => false⟩
  have hp_dist : 2 * dist pV (PMF.uniformOfFintype (∀ i : ↥(incidentEdges m v), Bool)) ≤
      (1 : ℝ) / 8 := two_mul_dist_le_of_klToUnif pV hklA
  have hq_dist : 2 * dist qV (PMF.uniformOfFintype (∀ i : ↥(incidentEdges m v), Bool)) ≤
      (1 : ℝ) / 8 := two_mul_dist_le_of_klToUnif qV hklB
  let flip : (∀ i : ↥(incidentEdges m v), Bool) ≃ (∀ i : ↥(incidentEdges m v), Bool) :=
    { toFun := fun s i => xor (s i) (sinkTarget m v i)
      invFun := fun s i => xor (s i) (sinkTarget m v i)
      left_inv := fun s => funext fun i => by
        dsimp; cases s i <;> cases sinkTarget m v i <;> simp
      right_inv := fun s => funext fun i => by
        dsimp; cases s i <;> cases sinkTarget m v i <;> simp }
  have hcard_res : Fintype.card (∀ i : ↥(incidentEdges m v), Bool) = 2 ^ (m - 1) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, card_incidentEdges m v]
  have hstar := star_intersection_dist_bound pV qV flip hp_dist hq_dist
  rw [hcard_res, Nat.cast_pow, Nat.cast_ofNat] at hstar
  have hPMF_A (s : ∀ i : ↥(incidentEdges m v), Bool) :
      (pV s).toReal =
        ((A.filter fun x => (incidentEdges m v).restrict x = s).card : ℝ) / (A.card : ℝ) := by
    dsimp only [pV]
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun x _ => by
      split_ifs <;> [exact PA.apply_ne_top x; exact ENNReal.zero_ne_top]]
    trans (∑ x : BitString (m.choose 2),
        if x ∈ A.filter (fun x => (incidentEdges m v).restrict x = s) then (A.card : ℝ)⁻¹ else 0)
    · refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hxA : x ∈ A <;> by_cases hxs : (incidentEdges m v).restrict x = s
      · simp [PA, PMF.uniformOfFinset_apply, hxA, hxs]
      · simp [hxA, hxs, Ne.symm hxs]
      · simp [PA, PMF.uniformOfFinset_apply, hxA]
      · simp [PA, PMF.uniformOfFinset_apply, hxA, hxs]
    · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hPMF_B (t : ∀ i : ↥(incidentEdges m v), Bool) :
      (qV t).toReal =
        ((B.filter fun y => (incidentEdges m v).restrict y = t).card : ℝ) / (B.card : ℝ) := by
    dsimp only [qV]
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun y _ => by
      split_ifs <;> [exact PB.apply_ne_top y; exact ENNReal.zero_ne_top]]
    trans (∑ y : BitString (m.choose 2),
        if y ∈ B.filter (fun y => (incidentEdges m v).restrict y = t) then (B.card : ℝ)⁻¹ else 0)
    · refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hyB : y ∈ B <;> by_cases hyt : (incidentEdges m v).restrict y = t
      · simp [PB, PMF.uniformOfFinset_apply, hyB, hyt]
      · simp [hyB, hyt, Ne.symm hyt]
      · simp [PB, PMF.uniformOfFinset_apply, hyB]
      · simp [PB, PMF.uniformOfFinset_apply, hyB, hyt]
    · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hcount_eq :
      (((A ×ˢ B).filter fun q => isSink m (fun e => xor (q.1 e) (q.2 e)) v = true).card : ℝ) /
        ((A.card : ℝ) * (B.card : ℝ)) =
        ∑ s : ∀ i : ↥(incidentEdges m v), Bool, (pV s).toReal * (qV (flip s)).toReal := by
    simp_rw [hPMF_A, hPMF_B]
    have hnat_eq :
        ((A ×ˢ B).filter fun q => isSink m (fun e => xor (q.1 e) (q.2 e)) v = true).card =
          ∑ s : ∀ i : ↥(incidentEdges m v), Bool,
            (A.filter fun x => (incidentEdges m v).restrict x = s).card *
              (B.filter fun y => (incidentEdges m v).restrict y = flip s).card := by
      have hpart : (A ×ˢ B).filter (fun q => isSink m (fun e => xor (q.1 e) (q.2 e)) v = true) =
          Finset.univ.biUnion fun s : ∀ i : ↥(incidentEdges m v), Bool =>
            (A.filter fun x => (incidentEdges m v).restrict x = s) ×ˢ
              (B.filter fun y => (incidentEdges m v).restrict y = flip s) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_univ,
          true_and]
        rw [isSink_iff_restrict_eq]
        constructor
        · rintro ⟨⟨hx, hy⟩, hs⟩
          refine ⟨(incidentEdges m v).restrict x, ⟨hx, rfl⟩, hy, ?_⟩
          ext i
          have hi := congrFun hs i
          simp only [flip, Equiv.coe_fn_mk] at hi ⊢
          cases hxi : x i.1 <;> cases hyi : y i.1 <;> cases hti : sinkTarget m v i <;>
            simp_all [Bool.xor]
        · rintro ⟨s, ⟨hx, hxs⟩, hy, hyf⟩
          refine ⟨⟨hx, hy⟩, ?_⟩
          ext i
          have hx_i : x i.1 = s i := by simpa using congrFun hxs i
          have hy_i : y i.1 = xor (s i) (sinkTarget m v i) := by
            simpa [flip] using congrFun hyf i
          change xor (x i.1) (y i.1) = sinkTarget m v i
          rw [hx_i, hy_i]
          cases s i <;> cases sinkTarget m v i <;> rfl
      rw [hpart, Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun s _ => Finset.card_product _ _
      · intro s₁ _ s₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        rintro ⟨x, y⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
        exact hne (h1.1.2.symm.trans h2.1.2)
    rw [hnat_eq]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => by ring
  have hAB_pos : (0 : ℝ) < (A.card : ℝ) * (B.card : ℝ) := by
    have ha : (0 : ℝ) < A.card := by exact_mod_cast hA_ne.card_pos
    have hb : (0 : ℝ) < B.card := by exact_mod_cast hB_ne.card_pos
    positivity
  have hdiv := hstar.trans_eq hcount_eq.symm
  rwa [le_div_iff₀ hAB_pos] at hdiv

private theorem sinkXor_rect_lower_bound {m D : ℕ} (_hm : 100 ≤ m) (hD : 1024 * D ≤ m)
    {A B : Finset (BitString (m.choose 2))}
    (hsize : (2 : ℝ) ^ (2 * m.choose 2) / (2 : ℝ) ^ D ≤ (A.card : ℝ) * (B.card : ℝ)) :
    (1 / 16 : ℝ) * ((m : ℝ) / (2 : ℝ) ^ (m - 1)) * ((A.card : ℝ) * (B.card : ℝ)) ≤
      (((A ×ˢ B).filter fun q => sinkXor m q.1 q.2 = true).card : ℝ) := by
  classical
  have hA_ne : A.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty, Nat.cast_zero, zero_mul] at hsize
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * m.choose 2) / (2 : ℝ) ^ D := by positivity
    linarith
  have hB_ne : B.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty, Nat.cast_zero, mul_zero] at hsize
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * m.choose 2) / (2 : ℝ) ^ D := by positivity
    linarith
  let PA := PMF.uniformOfFinset A hA_ne
  let PB := PMF.uniformOfFinset B hB_ne
  have hshA := shearer_two_cover m PA
  have hshB := shearer_two_cover m PB
  rw [Cslib.Probability.PMF.entropy_uniformOfFinset A hA_ne] at hshA
  rw [Cslib.Probability.PMF.entropy_uniformOfFinset B hB_ne] at hshB
  let klA : Fin m → ℝ := fun v =>
    have _ : Nonempty (∀ i : ↥(incidentEdges m v), Bool) := ⟨fun _ => false⟩
    klToUnif (PA.map (incidentEdges m v).restrict)
  let klB : Fin m → ℝ := fun v =>
    have _ : Nonempty (∀ i : ↥(incidentEdges m v), Bool) := ⟨fun _ => false⟩
    klToUnif (PB.map (incidentEdges m v).restrict)
  have hcard_res (v : Fin m) :
      Fintype.card (∀ i : ↥(incidentEdges m v), Bool) = 2 ^ (m - 1) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, card_incidentEdges m v]
  have hentA (v : Fin m) :
      Cslib.Probability.PMF.entropy (PA.map (incidentEdges m v).restrict) =
        ((m - 1 : ℕ) : ℝ) - klA v / Real.log 2 := by
    have _ : Nonempty (∀ i : ↥(incidentEdges m v), Bool) := ⟨fun _ => false⟩
    have h := entropy_eq_sub_klToUnif (PA.map (incidentEdges m v).restrict)
    rw [hcard_res v, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two,
      mul_one] at h
    exact h
  have hentB (v : Fin m) :
      Cslib.Probability.PMF.entropy (PB.map (incidentEdges m v).restrict) =
        ((m - 1 : ℕ) : ℝ) - klB v / Real.log 2 := by
    have _ : Nonempty (∀ i : ↥(incidentEdges m v), Bool) := ⟨fun _ => false⟩
    have h := entropy_eq_sub_klToUnif (PB.map (incidentEdges m v).restrict)
    rw [hcard_res v, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two,
      mul_one] at h
    exact h
  have hchoose_eq : 2 * m.choose 2 = m * (m - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
  have hlog_ge : (2 * m.choose 2 : ℝ) - (D : ℝ) ≤ Real.logb 2 A.card + Real.logb 2 B.card := by
    have hA_pos : (0 : ℝ) < A.card := by exact_mod_cast hA_ne.card_pos
    have hB_pos : (0 : ℝ) < B.card := by exact_mod_cast hB_ne.card_pos
    rw [← Real.logb_mul hA_pos.ne' hB_pos.ne']
    have hnum_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * m.choose 2) / (2 : ℝ) ^ D :=
      div_pos (pow_pos zero_lt_two _) (pow_pos zero_lt_two _)
    have hlb := Real.logb_le_logb_of_le one_lt_two hnum_pos hsize
    rw [Real.logb_div (pow_pos zero_lt_two _).ne' (pow_pos zero_lt_two _).ne',
      Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, mul_one] at hlb
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hlb
  have hsum_kl_div : (∑ v : Fin m, (klA v + klB v)) / Real.log 2 ≤ 2 * (D : ℝ) := by
    have hsum_ent : 2 * (Real.logb 2 A.card + Real.logb 2 B.card) ≤
        ∑ v : Fin m, (2 * ((m - 1 : ℕ) : ℝ) - (klA v + klB v) / Real.log 2) := by
      have hadd := add_le_add hshA hshB
      rw [← mul_add, ← Finset.sum_add_distrib] at hadd
      refine hadd.trans_eq (Finset.sum_congr rfl fun v _ => ?_)
      rw [hentA v, hentB v]
      ring
    have hsum_const : ∑ _v : Fin m, (2 * ((m - 1 : ℕ) : ℝ)) = 4 * (m.choose 2 : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : (m : ℝ) * (2 * ((m - 1 : ℕ) : ℝ)) = 2 * ((m * (m - 1) : ℕ) : ℝ) := by
        push_cast [Nat.cast_mul]; ring
      rw [this, ← hchoose_eq]
      push_cast; ring
    have hsplit : ∑ v : Fin m, (2 * ((m - 1 : ℕ) : ℝ) - (klA v + klB v) / Real.log 2) =
        4 * (m.choose 2 : ℝ) - (∑ v : Fin m, (klA v + klB v)) / Real.log 2 := by
      rw [Finset.sum_sub_distrib, hsum_const, Finset.sum_div]
    rw [hsplit] at hsum_ent
    linarith
  have hsum_kl : ∑ v : Fin m, (klA v + klB v) ≤ 2 * (D : ℝ) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog2_le : Real.log 2 ≤ 1 :=
      (Real.log_le_iff_le_exp zero_lt_two).mpr
        (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
    have h1 : ∑ v : Fin m, (klA v + klB v) ≤ 2 * (D : ℝ) * Real.log 2 := by
      rwa [div_le_iff₀ hlog2_pos] at hsum_kl_div
    have h2 : 2 * (D : ℝ) * Real.log 2 ≤ 2 * (D : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hlog2_le (by positivity)
    linarith
  let good : Finset (Fin m) := Finset.univ.filter fun v => klA v + klB v ≤ (1 : ℝ) / 256
  let bad : Finset (Fin m) := Finset.univ.filter fun v => ¬(klA v + klB v ≤ (1 : ℝ) / 256)
  have hklA_nn (v : Fin m) : 0 ≤ klA v := by
    have _ : Nonempty (∀ i : ↥(incidentEdges m v), Bool) := ⟨fun _ => false⟩
    exact klToUnif_nonneg _
  have hklB_nn (v : Fin m) : 0 ≤ klB v := by
    have _ : Nonempty (∀ i : ↥(incidentEdges m v), Bool) := ⟨fun _ => false⟩
    exact klToUnif_nonneg _
  have hbad_le : (bad.card : ℝ) * (1 / 256) ≤ 2 * (D : ℝ) := by
    calc (bad.card : ℝ) * (1 / 256)
        = ∑ _v ∈ bad, (1 : ℝ) / 256 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ bad, (klA v + klB v) := Finset.sum_le_sum fun v hv => by
            have hgt := (Finset.mem_filter.mp hv).2
            linarith [not_le.mp hgt]
      _ ≤ ∑ v : Fin m, (klA v + klB v) :=
            Finset.sum_le_univ_sum_of_nonneg fun v => add_nonneg (hklA_nn v) (hklB_nn v)
      _ ≤ 2 * (D : ℝ) := hsum_kl
  have hgood_ge : (m : ℝ) / 2 ≤ (good.card : ℝ) := by
    have hsum_c := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun v => klA v + klB v ≤ (1 : ℝ) / 256)
    rw [Finset.card_univ, Fintype.card_fin] at hsum_c
    have hr : (good.card : ℝ) + (bad.card : ℝ) = (m : ℝ) := by exact_mod_cast hsum_c
    have hDr : (512 * (D : ℝ)) ≤ (m : ℝ) / 2 := by
      have : (1024 * (D : ℝ)) ≤ (m : ℝ) := by exact_mod_cast hD
      linarith
    linarith
  have hgood_bound (v : Fin m) (hv : v ∈ good) :
      1 / (8 * (2 : ℝ) ^ (m - 1)) * ((A.card : ℝ) * (B.card : ℝ)) ≤
        (((A ×ˢ B).filter fun q =>
          isSink m (fun e => xor (q.1 e) (q.2 e)) v = true).card : ℝ) := by
    have _ : Nonempty (∀ i : ↥(incidentEdges m v), Bool) := ⟨fun _ => false⟩
    have hkl : klA v + klB v ≤ (1 : ℝ) / 256 := (Finset.mem_filter.mp hv).2
    have hklA_le : klA v ≤ (1 : ℝ) / 256 := by linarith [hklB_nn v]
    have hklB_le : klB v ≤ (1 : ℝ) / 256 := by linarith [hklA_nn v]
    exact sinkXor_good_vertex_bound hA_ne hB_ne v hklA_le hklB_le
  have hdisj :
      (∑ v ∈ good,
        ((A ×ˢ B).filter fun q => isSink m (fun e => xor (q.1 e) (q.2 e)) v = true).card) ≤
        ((A ×ˢ B).filter fun q => sinkXor m q.1 q.2 = true).card := by
    rw [← Finset.card_biUnion]
    · refine Finset.card_le_card fun q hq => ?_
      obtain ⟨v, _, hqv⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨hqAB, hvs⟩ := Finset.mem_filter.mp hqv
      refine Finset.mem_filter.mpr ⟨hqAB, ?_⟩
      simp only [sinkXor, sink, decide_eq_true_eq]
      exact ⟨v, hvs⟩
    · intro v₁ _ v₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q h1 h2
      have hs1 := (Finset.mem_filter.mp h1).2
      have hs2 := (Finset.mem_filter.mp h2).2
      exact hne (isSink_unique hs1 hs2)
  have hdisj_r : (∑ v ∈ good, (((A ×ˢ B).filter fun q =>
      isSink m (fun e => xor (q.1 e) (q.2 e)) v = true).card : ℝ)) ≤
      (((A ×ˢ B).filter fun q => sinkXor m q.1 q.2 = true).card : ℝ) := by
    exact_mod_cast hdisj
  have hsum_good :
      (good.card : ℝ) * (1 / (8 * (2 : ℝ) ^ (m - 1)) * ((A.card : ℝ) * (B.card : ℝ))) ≤
        ∑ v ∈ good, (((A ×ˢ B).filter fun q =>
          isSink m (fun e => xor (q.1 e) (q.2 e)) v = true).card : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun v hv => hgood_bound v hv
  have hmul_good :
      ((m : ℝ) / 2) * (1 / (8 * (2 : ℝ) ^ (m - 1)) * ((A.card : ℝ) * (B.card : ℝ))) ≤
        (good.card : ℝ) * (1 / (8 * (2 : ℝ) ^ (m - 1)) * ((A.card : ℝ) * (B.card : ℝ))) :=
    mul_le_mul_of_nonneg_right hgood_ge (by positivity)
  refine le_trans ?_ (hmul_good.trans (hsum_good.trans hdisj_r))
  apply le_of_eq
  ring

private theorem pmf_toReal_measure_eq_tsum {α : Type*} (μ : PMF α) (s : Set α) :
    (μ.toOuterMeasure s).toReal = ∑' a, s.indicator (fun a => (μ a).toReal) a := by
  classical
  rw [PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq fun a =>
    ne_top_of_le_ne_top (μ.apply_ne_top a) (Set.indicator_le_self s μ a)]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ s <;> simp [Set.indicator, ha]

private theorem pow_eight_ninths_six_le : ((8 : ℝ) / 9) ^ 6 ≤ 1 / 2 := by norm_num

private theorem pmf_finset_sum_toOuterMeasure {P Q : Type*} (μ₀ : PMF P) (run : P → Q → Bool)
    (T : Finset Q) (hsumm : Summable fun p => (μ₀ p).toReal) :
    (∑ q ∈ T, (μ₀.toOuterMeasure {p | run p q = true}).toReal) =
      ∑' p, (μ₀ p).toReal * ((T.filter fun q => run p q = true).card : ℝ) := by
  classical
  simp_rw [pmf_toReal_measure_eq_tsum]
  have hs : ∀ q ∈ T, Summable (fun p : P =>
      ({p' : P | run p' q = true}).indicator (fun p => (μ₀ p).toReal) p) :=
    fun q _ => Summable.of_nonneg_of_le
      (fun _ => Set.indicator_nonneg (fun _ _ => ENNReal.toReal_nonneg) _)
      (fun p => by
        by_cases hp : run p q = true
        · simp [Set.indicator, hp]
        · simp [Set.indicator, hp, ENNReal.toReal_nonneg])
      hsumm
  rw [← Summable.tsum_finsetSum hs]
  refine tsum_congr fun p => ?_
  have hterm (q : Q) : ({p' : P | run p' q = true}).indicator (fun p => (μ₀ p).toReal) p =
      (μ₀ p).toReal * (if run p q = true then 1 else 0) := by
    simp only [Set.indicator, Set.mem_ofPred_eq]
    split_ifs <;> ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_boole]

private theorem coMa_expectation_good_protocol {m w d N : ℕ} (hm_pos_nat : 0 < m)
    (μ₀ : PublicCoin (BitString N) (BitString N) Bool)
    (G' S₁ : Finset (BitString N × BitString N))
    (hdepth : ∀ p ∈ μ₀.support, p.depth ≤ d)
    (hG'_ge : (2 : ℝ) ^ (2 * N) / (2 * (2 : ℝ) ^ w) ≤ (G'.card : ℝ))
    (hG'_acc : ∀ q ∈ G',
      1 - ((2 : ℝ)⁻¹) ^ (w + 10) ≤ (μ₀.toOuterMeasure {p | p.run q.1 q.2 = true}).toReal)
    (hS1_acc : ∀ q ∈ S₁,
      (μ₀.toOuterMeasure {p | p.run q.1 q.2 = true}).toReal ≤ ((2 : ℝ)⁻¹) ^ (w + 10))
    (hS1_r : (S₁.card : ℝ) ≤ ((m : ℝ) / (2 : ℝ) ^ (m - 1)) * (2 : ℝ) ^ (2 * N)) :
    ∃ p₀ : Protocol (BitString N) (BitString N) Bool, p₀.depth ≤ d ∧
      (1 / 8 : ℝ) * ((2 : ℝ) ^ (2 * N) / (2 : ℝ) ^ w) <
        ((G'.filter fun q => p₀.run q.1 q.2 = true).card : ℝ) -
          ((2 : ℝ) ^ 7 * ((2 : ℝ) ^ (m - 1) / (m : ℝ))) *
            ((S₁.filter fun q => p₀.run q.1 q.2 = true).card : ℝ) := by
  classical
  have hsumm_μ : Summable fun p => (μ₀ p).toReal :=
    ENNReal.summable_toReal (by rw [μ₀.tsum_coe]; exact ENNReal.one_ne_top)
  let coeff : ℝ := (2 : ℝ) ^ 7 * ((2 : ℝ) ^ (m - 1) / (m : ℝ))
  let target : ℝ := (2 : ℝ) ^ (2 * N) / (2 : ℝ) ^ w
  let score : Protocol (BitString N) (BitString N) Bool → ℝ := fun p =>
    ((G'.filter fun q => p.run q.1 q.2 = true).card : ℝ) -
      coeff * ((S₁.filter fun q => p.run q.1 q.2 = true).card : ℝ)
  have hexp_G' : (3 / 8 : ℝ) * target ≤
      ∑' p, (μ₀ p).toReal * ((G'.filter fun q => p.run q.1 q.2 = true).card : ℝ) := by
    rw [← pmf_finset_sum_toOuterMeasure μ₀ (fun p q => p.run q.1 q.2) G' hsumm_μ]
    have hsum_q : (1 - ((2 : ℝ)⁻¹) ^ (w + 10)) * (G'.card : ℝ) ≤
        ∑ q ∈ G', (μ₀.toOuterMeasure {p | p.run q.1 q.2 = true}).toReal := by
      rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hG'_acc
    have h1m : (3 / 4 : ℝ) ≤ 1 - ((2 : ℝ)⁻¹) ^ (w + 10) := by
      have hpow : ((2 : ℝ)⁻¹) ^ (w + 10) ≤ (2 : ℝ)⁻¹ ^ 2 :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      linarith only [hpow, show ((2 : ℝ)⁻¹) ^ 2 = (1 : ℝ) / 4 by norm_num]
    have hmul : (3 / 4 : ℝ) * (target / 2) ≤ (1 - ((2 : ℝ)⁻¹) ^ (w + 10)) * (G'.card : ℝ) :=
      mul_le_mul h1m (by simpa [target, div_div,
        mul_comm] using hG'_ge) (by positivity) (by positivity)
    linarith only [hmul, hsum_q]
  have hexp_S1 : coeff * ∑' p, (μ₀ p).toReal *
        ((S₁.filter fun q => p.run q.1 q.2 = true).card : ℝ) ≤ (1 / 8 : ℝ) * target := by
    rw [← pmf_finset_sum_toOuterMeasure μ₀ (fun p q => p.run q.1 q.2) S₁ hsumm_μ]
    have hsum_q : (∑ q ∈ S₁, (μ₀.toOuterMeasure {p | p.run q.1 q.2 = true}).toReal) ≤
        (S₁.card : ℝ) * ((2 : ℝ)⁻¹) ^ (w + 10) := by
      calc (∑ q ∈ S₁, (μ₀.toOuterMeasure {p | p.run q.1 q.2 = true}).toReal)
          ≤ ∑ _q ∈ S₁, ((2 : ℝ)⁻¹) ^ (w + 10) := Finset.sum_le_sum hS1_acc
        _ = (S₁.card : ℝ) * ((2 : ℝ)⁻¹) ^ (w + 10) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcoeff_nn : 0 ≤ coeff := by positivity
    refine (mul_le_mul_of_nonneg_left hsum_q hcoeff_nn).trans ?_
    have hmul2 : coeff * ((S₁.card : ℝ) * ((2 : ℝ)⁻¹) ^ (w + 10)) ≤
        coeff * (((m : ℝ) / (2 : ℝ) ^ (m - 1)) * (2 : ℝ) ^ (2 * N) * ((2 : ℝ)⁻¹) ^ (w + 10)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hS1_r (by positivity)) hcoeff_nn
    refine hmul2.trans_eq ?_
    have hm_pos : (m : ℝ) ≠ 0 := by exact_mod_cast hm_pos_nat.ne'
    have h2m : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
    have h2w : (2 : ℝ) ^ w ≠ 0 := by positivity
    have hpow_w : ((2 : ℝ)⁻¹) ^ (w + 10) = (1 / 1024 : ℝ) / (2 : ℝ) ^ w := by
      rw [pow_add, inv_pow, inv_pow]; norm_num [div_eq_mul_inv]; ring
    dsimp only [coeff, target]
    rw [hpow_w]
    field_simp [hm_pos, h2m, h2w]
    norm_num
  have hsumm_G' : Summable fun p =>
      (μ₀ p).toReal * ((G'.filter fun q => p.run q.1 q.2 = true).card : ℝ) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))
      (fun p => mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Finset.card_filter_le _ _)) ENNReal.toReal_nonneg)
      (hsumm_μ.mul_right (G'.card : ℝ))
  have hsumm_S1 : Summable fun p =>
      coeff * ((μ₀ p).toReal * ((S₁.filter fun q => p.run q.1 q.2 = true).card : ℝ)) :=
    (Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))
      (fun p => mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Finset.card_filter_le _ _)) ENNReal.toReal_nonneg)
      (hsumm_μ.mul_right (S₁.card : ℝ))).mul_left coeff
  have hexp_score : (1 / 4 : ℝ) * target ≤ ∑' p, (μ₀ p).toReal * score p := by
    have hsub := hsumm_G'.tsum_sub hsumm_S1
    have hrw : (fun p => (μ₀ p).toReal * ((G'.filter fun q => p.run q.1 q.2 = true).card : ℝ) -
        coeff * ((μ₀ p).toReal * ((S₁.filter fun q => p.run q.1 q.2 = true).card : ℝ))) =
        fun p => (μ₀ p).toReal * score p := by
      ext p; dsimp only [score]; ring
    rw [hrw, tsum_mul_left] at hsub
    have hG_lb : (3 / 8 : ℝ) * target ≤
        ∑' p, (μ₀ p).toReal * ((G'.filter fun q => p.run q.1 q.2 = true).card : ℝ) := hexp_G'
    linarith only [hsub, hG_lb, hexp_S1]
  have hex_p₀ : ∃ p₀ ∈ μ₀.support, (1 / 8 : ℝ) * target < score p₀ := by
    by_contra hnot
    push Not at hnot
    have hpt (p : Protocol (BitString N) (BitString N) Bool) :
        (μ₀ p).toReal * score p ≤ (μ₀ p).toReal * ((1 / 8 : ℝ) * target) := by
      by_cases hp : p ∈ μ₀.support
      · exact mul_le_mul_of_nonneg_left (hnot p hp) ENNReal.toReal_nonneg
      · have h0 : μ₀ p = 0 := (PMF.apply_eq_zero_iff μ₀ p).mpr hp
        simp [h0]
    have hsumm_sc : Summable fun p => (μ₀ p).toReal * score p :=
      (hsumm_G'.sub hsumm_S1).congr (fun p => by dsimp only [score]; ring)
    have hts := Summable.tsum_le_tsum hpt hsumm_sc (hsumm_μ.mul_right _)
    rw [tsum_mul_right] at hts
    have hsum1 : ∑' p, (μ₀ p).toReal = 1 := by
      rw [← ENNReal.tsum_toReal_eq (fun p => μ₀.apply_ne_top p), μ₀.tsum_coe, ENNReal.toReal_one]
    rw [hsum1, one_mul] at hts
    have hlt : (1 / 4 : ℝ) * target ≤ (1 / 8 : ℝ) * target := hexp_score.trans hts
    have hpos : (0 : ℝ) < target := by dsimp only [target]; positivity
    linarith only [hlt, hpos]
  obtain ⟨p₀, hp₀_supp, hscore_gt⟩ := hex_p₀
  exact ⟨p₀, hdepth p₀ hp₀_supp, hscore_gt⟩

private theorem sinkXor_leaf_contradiction {m w d D : ℕ} (hm100 : 100 ≤ m)
    (hD_le : 1024 * D ≤ m) (hD_eq : D = d + w + 10)
    {G' S₁ : Finset (BitString (m.choose 2) × BitString (m.choose 2))}
    (hS1_mem : ∀ q : BitString (m.choose 2) × BitString (m.choose 2),
      sinkXor m q.1 q.2 = true → q ∈ S₁)
    (p₀ : Protocol (BitString (m.choose 2)) (BitString (m.choose 2)) Bool)
    (hp₀_depth : p₀.depth ≤ d)
    (hscore_gt : (1 / 8 : ℝ) * ((2 : ℝ) ^ (2 * m.choose 2) / (2 : ℝ) ^ w) <
      ((G'.filter fun q => p₀.run q.1 q.2 = true).card : ℝ) -
        ((2 : ℝ) ^ 7 * ((2 : ℝ) ^ (m - 1) / (m : ℝ))) *
          ((S₁.filter fun q => p₀.run q.1 q.2 = true).card : ℝ)) :
    False := by
  classical
  let N := m.choose 2
  let coeff : ℝ := (2 : ℝ) ^ 7 * ((2 : ℝ) ^ (m - 1) / (m : ℝ))
  have hp₀_leaves : p₀.leafCount ≤ 2 ^ d :=
    p₀.leafCount_le_two_pow_depth.trans (Nat.pow_le_pow_right (by omega) hp₀_depth)
  let Ai : Fin p₀.leafCount → Finset (BitString N) := fun i =>
    Finset.univ.filter (· ∈ p₀.leafAlice i)
  let Bi : Fin p₀.leafCount → Finset (BitString N) := fun i =>
    Finset.univ.filter (· ∈ p₀.leafBob i)
  let T_leaves : Finset (Fin p₀.leafCount) :=
    Finset.univ.filter fun i => p₀.leafOutput i = true
  let L_leaves : Finset (Fin p₀.leafCount) :=
    T_leaves.filter fun i => (2 : ℝ) ^ (2 * N) / (2 : ℝ) ^ D ≤ (Ai i).card * (Bi i).card
  let S_leaves : Finset (Fin p₀.leafCount) :=
    T_leaves.filter fun i => ¬((2 : ℝ) ^ (2 * N) / (2 : ℝ) ^ D ≤ (Ai i).card * (Bi i).card)
  let L : ℝ := ∑ i ∈ L_leaves, ((Ai i).card : ℝ) * ((Bi i).card : ℝ)
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun _ _ => by positivity
  have hacc_sub : (G'.filter fun q => p₀.run q.1 q.2 = true) ⊆
      T_leaves.biUnion fun i => Ai i ×ˢ Bi i := by
    intro ⟨x, y⟩ hq
    have hrun := (Finset.mem_filter.mp hq).2
    refine Finset.mem_biUnion.mpr ⟨p₀.leaf x y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [← Protocol.run_eq_leafOutput_leaf]
      exact hrun
    · exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Protocol.mem_leafAlice_leaf⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, Protocol.mem_leafBob_leaf⟩⟩
  have hG'_up : ((G'.filter fun q => p₀.run q.1 q.2 = true).card : ℝ) ≤
      L + ((2 : ℝ) ^ (2 * N) / (2 : ℝ) ^ w) / 1024 := by
    have hcard_le : (G'.filter fun q => p₀.run q.1 q.2 = true).card ≤
        ∑ i ∈ T_leaves, (Ai i).card * (Bi i).card := by
      calc _ ≤ (T_leaves.biUnion fun i => Ai i ×ˢ Bi i).card := Finset.card_le_card hacc_sub
        _ ≤ ∑ i ∈ T_leaves, (Ai i ×ˢ Bi i).card := Finset.card_biUnion_le
        _ = ∑ i ∈ T_leaves, (Ai i).card * (Bi i).card :=
              Finset.sum_congr rfl fun i _ => Finset.card_product _ _
    have hr : ((G'.filter fun q => p₀.run q.1 q.2 = true).card : ℝ) ≤
        ∑ i ∈ T_leaves, ((Ai i).card : ℝ) * ((Bi i).card : ℝ) := by
      exact_mod_cast hcard_le
    have hpart : L + ∑ i ∈ S_leaves, ((Ai i).card : ℝ) * ((Bi i).card : ℝ) =
        ∑ i ∈ T_leaves, ((Ai i).card : ℝ) * ((Bi i).card : ℝ) :=
      Finset.sum_filter_add_sum_filter_not T_leaves
        (fun i => (2 : ℝ) ^ (2 * N) / (2 : ℝ) ^ D ≤ (Ai i).card * (Bi i).card)
        (fun i => ((Ai i).card : ℝ) * ((Bi i).card : ℝ))
    have hS_up : ∑ i ∈ S_leaves, ((Ai i).card : ℝ) * ((Bi i).card : ℝ) ≤
        ((2 : ℝ) ^ (2 * N) / (2 : ℝ) ^ w) / 1024 := by
      have hpt : ∀ i ∈ S_leaves, ((Ai i).card : ℝ) * ((Bi i).card : ℝ) ≤
          (2 : ℝ) ^ (2 * N) / (2 : ℝ) ^ D := fun i hi =>
        (not_le.mp (Finset.mem_filter.mp hi).2).le
      calc ∑ i ∈ S_leaves, ((Ai i).card : ℝ) * ((Bi i).card : ℝ)
          ≤ ∑ _i ∈ S_leaves, (2 : ℝ) ^ (2 * N) / (2 : ℝ) ^ D := Finset.sum_le_sum hpt
        _ = (S_leaves.card : ℝ) * ((2 : ℝ) ^ (2 * N) / (2 : ℝ) ^ D) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ d * ((2 : ℝ) ^ (2 * N) / (2 : ℝ) ^ D) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hsc : S_leaves.card ≤ 2 ^ d :=
                ((Finset.card_le_univ S_leaves).trans (by simp)).trans hp₀_leaves
              exact_mod_cast hsc
        _ = ((2 : ℝ) ^ (2 * N) / (2 : ℝ) ^ w) / 1024 := by
              have h2d : (2 : ℝ) ^ d ≠ 0 := by positivity
              have h2w : (2 : ℝ) ^ w ≠ 0 := by positivity
              rw [hD_eq, pow_add, pow_add]
              field_simp [h2d, h2w]
              norm_num
    linarith only [hr, hpart, hS_up]
  have hS1_low : 8 * L ≤ coeff * ((S₁.filter fun q => p₀.run q.1 q.2 = true).card : ℝ) := by
    have hsub_u : L_leaves.biUnion (fun i => (Ai i ×ˢ Bi i).filter fun q =>
        sinkXor m q.1 q.2 = true) ⊆ S₁.filter fun q => p₀.run q.1 q.2 = true := by
      rintro ⟨x, y⟩ hq
      obtain ⟨i, hiL, hqR⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨hqAB, hsink⟩ := Finset.mem_filter.mp hqR
      obtain ⟨hxA, hyB⟩ := Finset.mem_product.mp hqAB
      have hiT := (Finset.mem_filter.mp hiL).1
      have hout : p₀.leafOutput i = true := (Finset.mem_filter.mp hiT).2
      have hrun : p₀.run x y = true :=
        (Protocol.run_eq_leafOutput (Finset.mem_filter.mp hxA).2
          (Finset.mem_filter.mp hyB).2).trans hout
      exact Finset.mem_filter.mpr ⟨hS1_mem (x, y) hsink, hrun⟩
    have hdisj_L : Set.PairwiseDisjoint (L_leaves : Set (Fin p₀.leafCount))
        (fun i => (Ai i ×ˢ Bi i).filter fun q => sinkXor m q.1 q.2 = true) := by
      intro i _ j _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      have h1AB := (Finset.mem_filter.mp h1).1
      have h2AB := (Finset.mem_filter.mp h2).1
      have hx1 : x ∈ p₀.leafAlice i := (Finset.mem_filter.mp (Finset.mem_product.mp h1AB).1).2
      have hy1 : y ∈ p₀.leafBob i := (Finset.mem_filter.mp (Finset.mem_product.mp h1AB).2).2
      have hx2 : x ∈ p₀.leafAlice j := (Finset.mem_filter.mp (Finset.mem_product.mp h2AB).1).2
      have hy2 : y ∈ p₀.leafBob j := (Finset.mem_filter.mp (Finset.mem_product.mp h2AB).2).2
      exact hne ((Protocol.leaf_eq_iff.mpr ⟨hx1, hy1⟩).symm.trans
        (Protocol.leaf_eq_iff.mpr ⟨hx2, hy2⟩))
    have hcard_ge : ∑ i ∈ L_leaves,
        (((Ai i ×ˢ Bi i).filter fun q => sinkXor m q.1 q.2 = true).card : ℝ) ≤
        ((S₁.filter fun q => p₀.run q.1 q.2 = true).card : ℝ) := by
      have hnat : ∑ i ∈ L_leaves, ((Ai i ×ˢ Bi i).filter fun q => sinkXor m q.1 q.2 = true).card ≤
          (S₁.filter fun q => p₀.run q.1 q.2 = true).card := by
        rw [← Finset.card_biUnion hdisj_L]
        exact Finset.card_le_card hsub_u
      exact_mod_cast hnat
    have hrect_sum : (1 / 16 : ℝ) * ((m : ℝ) / (2 : ℝ) ^ (m - 1)) * L ≤
        ((S₁.filter fun q => p₀.run q.1 q.2 = true).card : ℝ) := by
      have hpt : ∀ i ∈ L_leaves,
          (1 / 16 : ℝ) * ((m : ℝ) / (2 : ℝ) ^ (m - 1)) * (((Ai i).card : ℝ) * ((Bi i).card : ℝ)) ≤
            (((Ai i ×ˢ Bi i).filter fun q => sinkXor m q.1 q.2 = true).card : ℝ) := by
        intro i hi
        exact sinkXor_rect_lower_bound hm100 hD_le (Finset.mem_filter.mp hi).2
      have hs := Finset.sum_le_sum hpt
      rw [← Finset.mul_sum] at hs
      exact hs.trans hcard_ge
    have hmul_c := mul_le_mul_of_nonneg_left hrect_sum (by positivity : 0 ≤ coeff)
    refine le_trans (le_of_eq ?_) hmul_c
    have hm_pos : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    dsimp only [coeff]
    field_simp [hm_pos]
    ring
  have hscore_up : ((G'.filter fun q => p₀.run q.1 q.2 = true).card : ℝ) -
      coeff * ((S₁.filter fun q => p₀.run q.1 q.2 = true).card : ℝ) ≤
      ((2 : ℝ) ^ (2 * N) / (2 : ℝ) ^ w) / 1024 := by
    linarith only [hG'_up, hS1_low, hL_nn]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * N) / (2 : ℝ) ^ w := by positivity
  linarith only [hscore_gt, hscore_up, hpos]

/-- **Chattopadhyay–Mande–Sherif lower bound**: any `coMA^{cc}` protocol computing `sinkXor m`
must have cost `Ω(√m)`; concretely, if `16384 * (c + 10) ^ 2 ≤ m`, then
`¬(coMaComplexity (sinkXor m) ≤ c)`. -/
theorem coMaComplexity_sinkXor_ge (m c : ℕ) (hm : 16384 * (c + 10) ^ 2 ≤ m) :
    ¬(coMaComplexity (sinkXor m) ≤ c) := by
  classical
  intro hle
  rw [coMaComplexity_le_iff] at hle
  obtain ⟨π, hcomp, hcost⟩ := hle
  let N := m.choose 2
  let w := π.witnessBits
  let a := π.verifierDepth
  have hw_le : w ≤ c := le_trans (Nat.le_add_right w a) hcost
  have ha_le : a ≤ c := le_trans (Nat.le_add_left a w) hcost
  let r := 6 * (w + 10)
  let d := 2 * r * a
  let D := d + w + 10
  have hD_le : 1024 * D ≤ m := by
    have hr_le : r ≤ 6 * (c + 10) := by omega
    have hd_le : d ≤ 12 * (c + 10) ^ 2 := by
      calc d = 2 * r * a := rfl
        _ ≤ 2 * (6 * (c + 10)) * (c + 10) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 2 hr_le) (ha_le.trans (by omega))
        _ = 12 * (c + 10) ^ 2 := by ring
    have hD_bound : D ≤ 13 * (c + 10) ^ 2 := by
      have hc1 : c + 10 ≤ (c + 10) ^ 2 := Nat.le_self_pow (by omega) _
      omega
    calc 1024 * D ≤ 1024 * (13 * (c + 10) ^ 2) := Nat.mul_le_mul_left _ hD_bound
      _ = 13312 * (c + 10) ^ 2 := by ring
      _ ≤ 16384 * (c + 10) ^ 2 := by omega
      _ ≤ m := hm
  have hm100 : 100 ≤ m := le_trans (by
    have : 1 ≤ (c + 10) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    nlinarith) hm
  let μ : BitString w → PublicCoin (BitString N) (BitString N) Bool :=
    fun u => (π.verifiers u).amplify r
  have hdepth (u : BitString w) : ∀ p ∈ (μ u).support, p.depth ≤ d := by
    intro p hp
    have hle_d := PublicCoin.depth_le_depth hp
    have damp := PublicCoin.depth_amplify_le (π.depth_le u) r
    have hfin : (μ u).depth ≤ (d : ℕ∞) := by simpa [μ, d] using damp
    exact_mod_cast hle_d.trans hfin
  have herr_bound : ((4 : ℝ) * (1 / 3) * (1 - 1 / 3)) ^ r ≤ ((2 : ℝ)⁻¹) ^ (w + 10) := by
    have h89 : (4 : ℝ) * (1 / 3) * (1 - 1 / 3) = (8 : ℝ) / 9 := by norm_num
    rw [h89, show r = 6 * (w + 10) from rfl, pow_mul, show ((2 : ℝ)⁻¹) = 1 / 2 by norm_num]
    exact pow_le_pow_left₀ (by positivity) pow_eight_ninths_six_le (w + 10)
  have herr_false (x y : BitString N) (hxy : sinkXor m x y = false) :
      ∃ u : BitString w,
        1 - ((2 : ℝ)⁻¹) ^ (w + 10) ≤
          ((μ u).toOuterMeasure {p | p.run x y = true}).toReal := by
    have hnot : (!sinkXor m x y) = true := by simp [hxy]
    obtain ⟨u, hu⟩ := (hcomp x y).1 hnot
    refine ⟨u, ?_⟩
    have hsol0 : (π.verifiers u).Solves (1 / 3) (fun _ _ b => true = b) {x} {y} := by
      intro x' hx' y' hy'
      rw [Set.mem_singleton_iff.mp hx', Set.mem_singleton_iff.mp hy']
      rw [MaProtocol.acceptProb_eq] at hu
      have heq_set : {p : Protocol (BitString N) (BitString N) Bool | ¬(true = p.run x y)} =
          {p : Protocol (BitString N) (BitString N) Bool | p.run x y ≠ true} := by
        ext p; exact ne_comm
      change ((π.verifiers u).toOuterMeasure
        {p : Protocol (BitString N) (BitString N) Bool | ¬(true = p.run x y)}).toReal ≤ 1 / 3
      rw [heq_set]
      change PublicCoin.errorProb (π.verifiers u) (fun _ _ b => b = true) x y ≤ 1 / 3
      linarith
    have hamp := PublicCoin.Solves.amplify (f := fun _ _ => true) hsol0 (by norm_num) r
    have herr := hamp x rfl y rfl
    have hcompl : 1 - PublicCoin.errorProb (μ u) (fun _ _ b => true = b) x y =
        ((μ u).toOuterMeasure {p | p.run x y = true}).toReal := by
      have hsum := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (μ u)
        {p : Protocol (BitString N) (BitString N) Bool | ¬(true = p.run x y)}
      have hcomp_eq : ({p : Protocol (BitString N) (BitString N) Bool | ¬(true = p.run x y)})ᶜ =
          {p : Protocol (BitString N) (BitString N) Bool | p.run x y = true} := by
        ext p
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]
        exact eq_comm
      rw [hcomp_eq] at hsum
      have he : PublicCoin.errorProb (μ u) (fun _ _ b => true = b) x y =
          ((μ u).toOuterMeasure {p | ¬(true = p.run x y)}).toReal := rfl
      linarith
    have hle_ep : PublicCoin.errorProb (μ u) (fun _ _ b => true = b) x y ≤
        ((2 : ℝ)⁻¹) ^ (w + 10) :=
      herr.trans herr_bound
    linarith
  have herr_true (x y : BitString N) (hxy : sinkXor m x y = true) (u : BitString w) :
      ((μ u).toOuterMeasure {p | p.run x y = true}).toReal ≤ ((2 : ℝ)⁻¹) ^ (w + 10) := by
    have hnot : (!sinkXor m x y) = false := by simp [hxy]
    have hu := (hcomp x y).2 hnot u
    have hsol0 : (π.verifiers u).Solves (1 / 3) (fun _ _ b => false = b) {x} {y} := by
      intro x' hx' y' hy'
      rw [Set.mem_singleton_iff.mp hx', Set.mem_singleton_iff.mp hy']
      have hsum := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (π.verifiers u)
        {p : Protocol (BitString N) (BitString N) Bool | p.run x y ≠ true}
      have hc : ({p : Protocol (BitString N) (BitString N) Bool | p.run x y ≠ true})ᶜ =
          {p : Protocol (BitString N) (BitString N) Bool | ¬(false = p.run x y)} := by
        ext p
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, ne_eq]
        cases p.run x y <;> simp
      rw [hc] at hsum
      have he1 : PublicCoin.errorProb (π.verifiers u) (fun _ _ b => b = true) x y =
          ((π.verifiers u).toOuterMeasure {p | p.run x y ≠ true}).toReal := rfl
      have he2 : PublicCoin.errorProb (π.verifiers u) (fun _ _ b => false = b) x y =
          ((π.verifiers u).toOuterMeasure {p | ¬(false = p.run x y)}).toReal := rfl
      rw [MaProtocol.acceptProb_eq] at hu
      linarith
    have hamp := PublicCoin.Solves.amplify (f := fun _ _ => false) hsol0 (by norm_num) r
    have herr := hamp x rfl y rfl
    have heq : ((μ u).toOuterMeasure {p | p.run x y = true}).toReal =
        PublicCoin.errorProb (μ u) (fun _ _ b => false = b) x y := by
      have hp : PublicCoin.errorProb (μ u) (fun _ _ b => false = b) x y =
          ((μ u).toOuterMeasure {p | ¬(false = p.run x y)}).toReal := rfl
      rw [hp]
      congr 2
      ext p
      simp only [Set.mem_ofPred_eq]
      cases p.run x y <;> simp
    rw [heq]
    exact herr.trans herr_bound
  let S₁ : Finset (BitString N × BitString N) :=
    Finset.univ.filter fun q => sinkXor m q.1 q.2 = true
  have hS1_card : S₁.card ≤ m * 2 ^ (2 * N - (m - 1)) := by
    have hsub : S₁ ⊆ Finset.univ.biUnion fun v : Fin m =>
        Finset.univ.filter fun q : BitString N × BitString N =>
          isSink m (fun e => xor (q.1 e) (q.2 e)) v = true := by
      intro q hq
      have hT := (Finset.mem_filter.mp hq).2
      simp only [sinkXor, sink, decide_eq_true_eq] at hT
      obtain ⟨v, hv⟩ := hT
      exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hv⟩⟩
    have hfiber (v : Fin m) :
        (Finset.univ.filter fun q : BitString N × BitString N =>
          isSink m (fun e => xor (q.1 e) (q.2 e)) v = true).card ≤ 2 ^ (2 * N - (m - 1)) := by
      let comp := (Finset.univ : Finset (Fin N)) \ incidentEdges m v
      have hcard_le : (Finset.univ.filter fun q : BitString N × BitString N =>
            isSink m (fun e' => xor (q.1 e') (q.2 e')) v = true).card ≤
          Fintype.card (BitString N × (∀ i : ↥comp, Bool)) := by
        refine Finset.card_le_card_of_injOn (fun q => (q.1, comp.restrict q.2))
          (fun _ _ => Finset.mem_univ _) fun q₁ hq₁ q₂ hq₂ heq => ?_
        dsimp only at heq
        have hs1 : (incidentEdges m v).restrict (fun i => xor (q₁.1 i) (q₁.2 i)) =
            sinkTarget m v := (isSink_iff_restrict_eq _ v).mp (Finset.mem_filter.mp hq₁).2
        have hs2 : (incidentEdges m v).restrict (fun i => xor (q₂.1 i) (q₂.2 i)) =
            sinkTarget m v := (isSink_iff_restrict_eq _ v).mp (Finset.mem_filter.mp hq₂).2
        have hx : q₁.1 = q₂.1 :=
          congrArg (fun p : BitString N × (∀ i : ↥comp, Bool) => p.1) heq
        have hyc : comp.restrict q₁.2 = comp.restrict q₂.2 :=
          congrArg (fun p : BitString N × (∀ i : ↥comp, Bool) => p.2) heq
        apply Prod.ext hx
        ext i
        by_cases hi : i ∈ incidentEdges m v
        · have h1 : xor (q₁.1 i) (q₁.2 i) = sinkTarget m v ⟨i, hi⟩ := congrFun hs1 ⟨i, hi⟩
          have h2 : xor (q₂.1 i) (q₂.2 i) = sinkTarget m v ⟨i, hi⟩ := congrFun hs2 ⟨i, hi⟩
          rw [hx] at h1
          have hxr : xor (q₂.1 i) (q₁.2 i) = xor (q₂.1 i) (q₂.2 i) := h1.trans h2.symm
          have hyi : q₁.2 i = q₂.2 i := by
            cases h1i : q₂.1 i <;> cases h2i : q₁.2 i <;> cases h3i : q₂.2 i <;>
              simp_all [Bool.xor]
          exact hyi
        · have hic : i ∈ comp := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
          have hyi : q₁.2 i = q₂.2 i := congrFun hyc ⟨i, hic⟩
          exact hyi
      have hcomp_card : comp.card = N - (m - 1) := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          card_incidentEdges m v]
      have hft : Fintype.card (BitString N × (∀ i : ↥comp, Bool)) = 2 ^ (2 * N - (m - 1)) := by
        rw [Fintype.card_prod, BitString.card, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_coe, hcomp_card, ← pow_add]
        have hmN : m - 1 ≤ N := by
          have hmul_le : (m - 1) * 2 ≤ m * (m - 1) := by nlinarith
          have hdiv : m - 1 ≤ m * (m - 1) / 2 := (Nat.le_div_iff_mul_le (by omega)).mpr hmul_le
          simpa [N, Nat.choose_two_right] using hdiv
        congr 1; omega
      exact hcard_le.trans_eq hft
    exact (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans
      ((Finset.sum_le_sum fun v _ => hfiber v).trans (by simp)))
  have hm1N : m - 1 ≤ 2 * N := by
    have hmul_le : (m - 1) * 2 ≤ m * (m - 1) := by nlinarith
    have hdiv : m - 1 ≤ m * (m - 1) / 2 := (Nat.le_div_iff_mul_le (by omega)).mpr hmul_le
    have hch : m - 1 ≤ N := by simpa [N, Nat.choose_two_right] using hdiv
    omega
  have hS1_r : (S₁.card : ℝ) ≤ ((m : ℝ) / (2 : ℝ) ^ (m - 1)) * (2 : ℝ) ^ (2 * N) := by
    have h1 : (S₁.card : ℝ) ≤ (m : ℝ) * (2 : ℝ) ^ (2 * N - (m - 1)) := by exact_mod_cast hS1_card
    refine h1.trans_eq ?_
    rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
    calc (m : ℝ) * (2 : ℝ) ^ (2 * N - (m - 1)) * (2 : ℝ) ^ (m - 1)
        = (m : ℝ) * ((2 : ℝ) ^ (2 * N - (m - 1)) * (2 : ℝ) ^ (m - 1)) := by ring
      _ = (m : ℝ) * (2 : ℝ) ^ (2 * N) := by rw [← pow_add, Nat.sub_add_cancel hm1N]
  let G : Finset (BitString N × BitString N) :=
    Finset.univ.filter fun q => sinkXor m q.1 q.2 = false
  have hG_ge : (2 : ℝ) ^ (2 * N) / 2 ≤ (G.card : ℝ) := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (BitString N × BitString N)))
      (p := fun q => sinkXor m q.1 q.2 = true)
    have hnot : (Finset.univ.filter fun q : BitString N × BitString N =>
        ¬sinkXor m q.1 q.2 = true) = G := by ext q; simp [G]
    rw [hnot, Finset.card_univ, Fintype.card_prod, BitString.card, ← pow_add,
      show N + N = 2 * N by ring] at hpart
    have h2m : 2 * m ≤ 2 ^ (m - 1) := by
      have hind : ∀ k, 10 ≤ k → 2 * (k + 1) ≤ 2 ^ k := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => norm_num
        | succ k _ ih => rw [pow_succ]; omega
      have h1 := hind (m - 1) (by omega)
      omega
    have hS1_r2 : (S₁.card : ℝ) ≤ (2 : ℝ) ^ (2 * N) / 2 := by
      have h2S : 2 * S₁.card ≤ 2 ^ (2 * N) := calc
        2 * S₁.card ≤ 2 * (m * 2 ^ (2 * N - (m - 1))) := Nat.mul_le_mul_left 2 hS1_card
        _ = (2 * m) * 2 ^ (2 * N - (m - 1)) := by ring
        _ ≤ 2 ^ (m - 1) * 2 ^ (2 * N - (m - 1)) := Nat.mul_le_mul_right _ h2m
        _ = 2 ^ (2 * N) := by rw [← pow_add, Nat.add_sub_of_le hm1N]
      have : (2 : ℝ) * S₁.card ≤ (2 : ℝ) ^ (2 * N) := by exact_mod_cast h2S
      linarith
    have hpart_r : (S₁.card : ℝ) + (G.card : ℝ) = (2 : ℝ) ^ (2 * N) := by exact_mod_cast hpart
    linarith
  let Gu : BitString w → Finset (BitString N × BitString N) := fun u =>
    G.filter fun q => 1 - ((2 : ℝ)⁻¹) ^ (w + 10) ≤
      ((μ u).toOuterMeasure {p | p.run q.1 q.2 = true}).toReal
  have hG_cov : G ⊆ Finset.univ.biUnion Gu := by
    intro q hq
    obtain ⟨u, hu⟩ := herr_false q.1 q.2 (Finset.mem_filter.mp hq).2
    exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hq, hu⟩⟩
  have hsum_Gu : G.card ≤ ∑ u : BitString w, (Gu u).card :=
    (Finset.card_le_card hG_cov).trans Finset.card_biUnion_le
  have hex_u₀ : ∃ u₀ : BitString w, (G.card : ℝ) ≤ (2 : ℝ) ^ w * ((Gu u₀).card : ℝ) := by
    by_contra hnot
    push Not at hnot
    have hlt : (∑ u : BitString w, ((Gu u).card : ℝ)) <
        ∑ _u : BitString w, (G.card : ℝ) / (2 : ℝ) ^ w := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun u _ => ?_
      have := hnot u
      rwa [lt_div_iff₀' (by positivity)]
    have hconst : ∑ _u : BitString w, (G.card : ℝ) / (2 : ℝ) ^ w = (G.card : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, BitString.card, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ (by positivity)]
    have hsum_r : (G.card : ℝ) ≤ ∑ u : BitString w, ((Gu u).card : ℝ) := by
      exact_mod_cast hsum_Gu
    linarith
  obtain ⟨u₀, hu₀⟩ := hex_u₀
  let G' := Gu u₀
  have hG'_ge : (2 : ℝ) ^ (2 * N) / (2 * (2 : ℝ) ^ w) ≤ (G'.card : ℝ) := by
    linarith [show (2 : ℝ) ^ (2 * N) / 2 ≤ (2 : ℝ) ^ w * (G'.card : ℝ) from hG_ge.trans hu₀,
      show (2 : ℝ) ^ (2 * N) / (2 * (2 : ℝ) ^ w) = ((2 : ℝ) ^ (2 * N) / 2) / (2 : ℝ) ^ w by ring,
      (div_le_iff₀' (by positivity : (0 : ℝ) < (2 : ℝ) ^ w)).mpr (le_trans hG_ge hu₀)]
  obtain ⟨p₀, hp₀_depth, hscore_gt⟩ := coMa_expectation_good_protocol (by omega : 0 < m)
    (μ u₀) G' S₁ (hdepth u₀) hG'_ge (fun q hq => (Finset.mem_filter.mp hq).2)
    (fun q hq => herr_true q.1 q.2 (Finset.mem_filter.mp hq).2 u₀) hS1_r
  exact sinkXor_leaf_contradiction hm100 hD_le rfl
    (fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩) p₀ hp₀_depth hscore_gt

/-- `sinkXorFamily ∉ ClasscoMAcc`. -/
theorem sinkXorFamily_not_mem_classcoMAcc : sinkXorFamily ∉ ClasscoMAcc := by
  rintro ⟨C, k, hF⟩
  have hpow : ∃ t : ℕ, 4 ≤ t ∧
      (16384 * (C * (t + 2) ^ k + 10) ^ 2 + 1) ^ 2 ≤ 2 * 2 ^ t := by
    let B : ℕ → ℕ := fun t => 16384 * (C * (t + 2) ^ k + 10) ^ 2 + 1
    have hlim : Filter.Tendsto (fun t : ℕ => ((B t : ℝ) ^ 2) / (2 : ℝ) ^ t)
        Filter.atTop (nhds 0) := by
      have hpoly : ∃ K : ℕ, ∀ t : ℕ, (B t : ℝ) ^ 2 ≤ (K : ℝ) * ((t + 2 : ℝ) ^ (4 * k + 1)) := by
        refine ⟨(16384 * (C + 10) ^ 2 + 1) ^ 2, fun t => ?_⟩
        have h2 : C * (t + 2) ^ k + 10 ≤ (C + 10) * (t + 2) ^ k := by
          have ht : 1 ≤ (t + 2) ^ k := Nat.one_le_pow k _ (by omega)
          nlinarith
        have h3 : B t ≤ 16384 * ((C + 10) * (t + 2) ^ k) ^ 2 + 1 := by
          dsimp only [B]
          have : (C * (t + 2) ^ k + 10) ^ 2 ≤ ((C + 10) * (t + 2) ^ k) ^ 2 :=
            Nat.pow_le_pow_left h2 2
          omega
        have h4 : B t ≤ (16384 * (C + 10) ^ 2 + 1) * (t + 2) ^ (2 * k) := by
          have hp : 1 ≤ (t + 2) ^ (2 * k) := Nat.one_le_pow (2 * k) _ (by omega)
          have heq : ((C + 10) * (t + 2) ^ k) ^ 2 = (C + 10) ^ 2 * (t + 2) ^ (2 * k) := by
            rw [mul_pow, ← pow_mul, mul_comm k 2]
          rw [heq] at h3
          nlinarith
        have h5 : (B t) ^ 2 ≤ ((16384 * (C + 10) ^ 2 + 1) ^ 2) * (t + 2) ^ (4 * k + 1) := by
          have hsq := Nat.pow_le_pow_left h4 2
          rw [mul_pow, ← pow_mul, show 2 * k * 2 = 4 * k by ring] at hsq
          have hle : (t + 2) ^ (4 * k) ≤ (t + 2) ^ (4 * k + 1) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          exact hsq.trans (Nat.mul_le_mul_left _ hle)
        exact_mod_cast h5
      obtain ⟨K, hK⟩ := hpoly
      have h0 : Filter.Tendsto (fun t : ℕ => ((K : ℝ) * ((t + 2 : ℝ) ^ (4 * k + 1))) / (2 : ℝ) ^ t)
          Filter.atTop (nhds 0) := by
        have h1 := tendsto_pow_const_div_const_pow_of_one_lt (4 * k + 1) (one_lt_two : (1 : ℝ) < 2)
        have h2 := h1.comp (Filter.tendsto_add_atTop_nat 2)
        have hs : (fun t : ℕ => ((K : ℝ) * ((t + 2 : ℝ) ^ (4 * k + 1))) / (2 : ℝ) ^ t) =
            fun t : ℕ => (4 * (K : ℝ)) * (((t + 2 : ℕ) : ℝ) ^ (4 * k + 1) / (2 : ℝ) ^ (t + 2)) := by
          ext t; push_cast; rw [pow_add]; ring
        rw [hs]
        simpa using h2.const_mul (4 * (K : ℝ))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 ?_ ?_
      · intro t; positivity
      · intro t; exact div_le_div_of_nonneg_right (hK t) (by positivity)
    obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp hlim) 2 (by norm_num)
    refine ⟨max T 4, le_max_right _ _, ?_⟩
    set t := max T 4
    have hdist := hT t (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    have hr : ((B t : ℝ) ^ 2) < 2 * (2 : ℝ) ^ t := (div_lt_iff₀ (by positivity)).mp hdist
    have hn : (B t) ^ 2 ≤ 2 * 2 ^ t := by exact_mod_cast hr.le
    exact hn
  obtain ⟨t, ht4, ht_le⟩ := hpow
  set n := 2 ^ t
  set m := maxTourneyVertices n
  set c := C * (Nat.clog 2 (n + 2)) ^ k
  have hclog_le : Nat.clog 2 (n + 2) ≤ t + 2 := by
    refine Nat.clog_le_of_le_pow ?_
    have h1 : 4 ≤ 2 ^ t := le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) ht4)
    rw [pow_add, show 2 ^ 2 = 4 by norm_num]
    omega
  have hc_le : c ≤ C * (t + 2) ^ k :=
    Nat.mul_le_mul_left C (Nat.pow_le_pow_left hclog_le k)
  have hm_sq : (16384 * (c + 10) ^ 2 + 1) ^ 2 < (m + 1) ^ 2 := by
    have hlt_ch := lt_maxTourneyVertices_succ_choose n
    have hch_le : (m + 1).choose 2 ≤ (m + 1) ^ 2 / 2 := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      have : (m + 1) * m ≤ (m + 1) ^ 2 := by nlinarith
      exact Nat.div_le_div_right this
    have hn2 : 2 * n < (m + 1) ^ 2 := by
      have h1 : 2 * n < 2 * ((m + 1) ^ 2 / 2) :=
        Nat.mul_lt_mul_of_pos_left (hlt_ch.trans_le hch_le) (by norm_num)
      have hdm : 2 * ((m + 1) ^ 2 / 2) ≤ (m + 1) ^ 2 := Nat.mul_div_le _ 2
      omega
    have hB : (16384 * (c + 10) ^ 2 + 1) ^ 2 ≤ (16384 * (C * (t + 2) ^ k + 10) ^ 2 + 1) ^ 2 := by
      refine Nat.pow_le_pow_left ?_ 2
      have hsq : (c + 10) ^ 2 ≤ (C * (t + 2) ^ k + 10) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    exact hB.trans_lt (ht_le.trans_lt (by simpa [n] using hn2))
  have hm_gt : 16384 * (c + 10) ^ 2 + 1 < m + 1 := by
    by_contra hnot
    push Not at hnot
    have := Nat.pow_le_pow_left hnot 2
    omega
  have hm_ge : 16384 * (c + 10) ^ 2 ≤ m := by omega
  let pad : BitString (m.choose 2) → BitString n := fun x i =>
    if hi : i.1 < m.choose 2 then x ⟨i.1, hi⟩ else false
  have hsink_pad (x y : BitString (m.choose 2)) :
      sinkXor m x y = sinkXorFamily n (pad x) (pad y) := by
    dsimp only [sinkXorFamily]
    congr 1
    · ext e; simp [pad, e.isLt]
    · ext e; simp [pad, e.isLt]
  have hcomap : coMaComplexity (sinkXor m) ≤ coMaComplexity (sinkXorFamily n) := by
    have hsf : sinkXor m = fun x y => sinkXorFamily n (pad x) (pad y) := by
      ext x y; exact hsink_pad x y
    rw [hsf]
    exact coMaComplexity_comap_le (sinkXorFamily n) pad pad
  exact coMaComplexity_sinkXor_ge m c hm_ge (hcomap.trans (hF n))

end SinkXorLowerBound

section Theorem4

/-- **Theorem 4 (primary statement)**: `UP^{EQcc} ⊄ coMA^{cc}`, witnessed by `sinkXorFamily`. -/
theorem theorem4_not_classUPEQcc_subset_classcoMAcc : ¬(ClassUPEQcc ⊆ ClasscoMAcc) :=
  fun hsub => sinkXorFamily_not_mem_classcoMAcc (hsub sinkXorFamily_mem_classUPEQcc)

/-- **Theorem 4 (corollary 1)**: `P^{EQcc} ≠ UP^{EQcc}` (Yannakakis's `P^{cc} = UP^{cc}` fails with
Equality oracles). -/
theorem theorem4_classPEQcc_ne_classUPEQcc : ClassPEQcc ≠ ClassUPEQcc := by
  intro heq
  apply theorem4_not_classUPEQcc_subset_classcoMAcc
  rw [← heq]
  exact classPEQcc_subset_classcoMAcc

/-- **Theorem 4 (corollary 2)**: `UP^{EQcc} ≠ coUP^{EQcc}` (`UP^{EQcc}` is not closed under
complement). -/
theorem theorem4_classUPEQcc_ne_classcoUPEQcc : ClassUPEQcc ≠ ClasscoUPEQcc := by
  intro heq
  have hneg_co : (fun n x y => !sinkXorFamily n x y) ∈ ClasscoUPEQcc := by
    change (fun n x y => !(!sinkXorFamily n x y)) ∈ ClassUPEQcc
    simpa [Bool.not_not] using sinkXorFamily_mem_classUPEQcc
  have hneg_up : (fun n x y => !sinkXorFamily n x y) ∈ ClassUPEQcc := by
    rwa [heq]
  have hneg_ma : (fun n x y => !sinkXorFamily n x y) ∈ ClassMAcc :=
    classUPEQcc_subset_classMAcc hneg_up
  exact sinkXorFamily_not_mem_classcoMAcc hneg_ma

end Theorem4

end Papers.lipics_itcs_2023_89

end
