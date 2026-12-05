module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: René Brandenberg, Paul Stursberg, "Extremal
   solutions for Network Flow with Differential Constraints -- A Generalization of Spanning
   Trees", arXiv:2308.07396v1, https://arxiv.org/abs/2308.07396v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07396.HardnessSound

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Integer Polyhedron Construction for Non-Extremal Rational Potentials

Constructs the integer half-space system encoding feasible differential potentials conforming to an
alpha-tree `F` and invokes `exists_two_distinct_rat_of_intPolyhedron` to extract two distinct
polynomial-bit-length rational potentials witnessing non-extremality.

## Main declarations

- `Papers.arxiv_2308_07396.RatPotentialFits`: predicate asserting normalized potential `x`,
  differential flow feasibility, and tight conformance along `(F, sideE, sideV)`.
- `Papers.arxiv_2308_07396.nonExtremal_exists_two_rat_potentials`: extracts two distinct
  bounded rational potentials realizing tight conformance for any non-extremal feasible flow.

## Source correspondence

Cramer-bounded rational witness existence in the proof of `thm:rep_prop_hard`, Section 4.2 of
`Paper-Flows.tex`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_07396

open Matrix

section PolyhedronWitness

/-- Normalized potential feasibility and tight face conformance along `(F, sideE, sideV)`. -/
def RatPotentialFits (G : RatNetworkInput) (F : AlphaForest (Fin G.numV) (Fin G.numE))
    (sideE : Fin G.numE → Bool) (sideV : Fin G.numV → Bool) (x : Fin G.numV → ℝ) : Prop :=
  x ⟨0, G.numV_pos⟩ = 0 ∧
  (G.toNetwork.elasticityMatrixᵀ *ᵥ x) ∈ G.toNetwork.diffFlowPolytope ∧
  (∀ e ∈ F.edgeSet,
    if !(sideE e) then ((G.toNetwork.elasticityMatrixᵀ *ᵥ x) e : EReal) =
        (G.toNetwork.fLower e : EReal)
    else ((G.toNetwork.elasticityMatrixᵀ *ᵥ x) e : EReal) =
        (G.toNetwork.fUpper e : EReal)) ∧
  (∀ v ∈ F.vertexSet,
    if !(sideV v) then
      ((-(G.toNetwork.incidenceMatrix *ᵥ
          (G.toNetwork.elasticityMatrixᵀ *ᵥ x)) v : ℝ) : EReal) =
        (G.toNetwork.pLower v : EReal)
    else
      ((-(G.toNetwork.incidenceMatrix *ᵥ
          (G.toNetwork.elasticityMatrixᵀ *ᵥ x)) v : ℝ) : EReal) =
        (G.toNetwork.pUpper v : EReal))

lemma RatPotentialFits_def (G : RatNetworkInput) (F : AlphaForest (Fin G.numV) (Fin G.numE))
    (sideE : Fin G.numE → Bool) (sideV : Fin G.numV → Bool) (x : Fin G.numV → ℝ) :
    RatPotentialFits G F sideE sideV x ↔
      x ⟨0, G.numV_pos⟩ = 0 ∧
      (G.toNetwork.elasticityMatrixᵀ *ᵥ x) ∈ G.toNetwork.diffFlowPolytope ∧
      (∀ e ∈ F.edgeSet,
        if !(sideE e) then ((G.toNetwork.elasticityMatrixᵀ *ᵥ x) e : EReal) =
            (G.toNetwork.fLower e : EReal)
        else ((G.toNetwork.elasticityMatrixᵀ *ᵥ x) e : EReal) =
            (G.toNetwork.fUpper e : EReal)) ∧
      (∀ v ∈ F.vertexSet,
        if !(sideV v) then
          ((-(G.toNetwork.incidenceMatrix *ᵥ
              (G.toNetwork.elasticityMatrixᵀ *ᵥ x)) v : ℝ) : EReal) =
            (G.toNetwork.pLower v : EReal)
        else
          ((-(G.toNetwork.incidenceMatrix *ᵥ
              (G.toNetwork.elasticityMatrixᵀ *ᵥ x)) v : ℝ) : EReal) =
            (G.toNetwork.pUpper v : EReal)) := Iff.rfl

private lemma nat_le_two_pow_self (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ']
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    omega

private def polyBInt (G : RatNetworkInput) (e : Fin G.numE) : ℤ :=
  ((G.b e).num.natAbs : ℤ) * ((gDENat G / (G.b e).den : ℕ) : ℤ)

private lemma polyBInt_cast (G : RatNetworkInput) (e : Fin G.numE) :
    (polyBInt G e : ℝ) = (gDENat G : ℝ) * G.toNetwork.b e := by
  have hd : (G.b e).den ∣ gDENat G := by
    rw [gDENat_def]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ e)
  have hmul : ((gDENat G / (G.b e).den : ℕ) : ℝ) * ((G.b e).den : ℝ) = (gDENat G : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hd
  have hbr := congrArg (Rat.cast : ℚ → ℝ) (rat_b_eq_nat_div G e)
  have hdp : ((G.b e).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (G.b e).den_pos.ne'
  simp only [polyBInt, RatNetworkInput.toNetwork_b, Int.cast_mul, Int.cast_natCast]
  calc ((G.b e).num.natAbs : ℝ) * ((gDENat G / (G.b e).den : ℕ) : ℝ)
      = (((G.b e).num.natAbs : ℝ) / ((G.b e).den : ℝ)) *
          (((gDENat G / (G.b e).den : ℕ) : ℝ) * ((G.b e).den : ℝ)) := by field_simp [hdp]
    _ = (G.b e : ℝ) * (gDENat G : ℝ) := by
        rw [hmul]
        simpa only [Rat.cast_div, Rat.cast_natCast] using congrArg (· * (gDENat G : ℝ)) hbr
    _ = (gDENat G : ℝ) * (G.b e : ℝ) := by ring

private def qSignedNum (q : ℚ) : ℤ :=
  if q < 0 then -(q.num.natAbs : ℤ) else (q.num.natAbs : ℤ)

private lemma qSignedNum_cast (q : ℚ) : (qSignedNum q : ℝ) / (q.den : ℝ) = (q : ℝ) := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (rat_of_ratTokens q)
  by_cases hq : q < 0
  · simpa [qSignedNum, hq] using h
  · simpa [qSignedNum, hq] using h

private lemma qSignedNum_natAbs (q : ℚ) : (qSignedNum q).natAbs = q.num.natAbs := by
  by_cases hq : q < 0
  · simp only [qSignedNum, hq, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]
  · simp only [qSignedNum, hq, ↓reduceIte, Int.natAbs_natCast]

private lemma div4_lt {a b n : ℕ} (ha : a ≤ b) (hb : b < a + 4 * n) : (b - a) / 4 < n :=
  (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)

private lemma mul4_add_sub_div (a e : ℕ) {k : ℕ} (hk : k < 4) : (a + 4 * e + k - a) / 4 = e := by
  rw [show a + 4 * e + k - a = k + 4 * e by omega, Nat.add_mul_div_left _ _ (by decide),
    Nat.div_eq_of_lt hk, zero_add]

private lemma mul4_add_sub_mod (a e : ℕ) {k : ℕ} (hk : k < 4) : (a + 4 * e + k - a) % 4 = k := by
  rw [show a + 4 * e + k - a = k + 4 * e by omega, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hk]

private lemma eq_add_mul4_div_mod {a b : ℕ} (hab : a ≤ b) :
    b = a + 4 * ((b - a) / 4) + (b - a) % 4 := by
  have h := Nat.div_add_mod (b - a) 4
  omega

private def polyEdgeRow (G : RatNetworkInput) (s : ℤ) (e : Fin G.numE) (q : ℚ) :
    (Fin G.numV → ℤ) × ℤ :=
  let c : ℤ := ((G.b e).num.natAbs : ℤ) * (q.den : ℤ)
  (fun j ↦ (if j = G.dst e then s * c else 0) + (if j = G.src e then -s * c else 0),
   s * qSignedNum q * ((G.b e).den : ℤ))

private def polyVertRow (G : RatNetworkInput) (s : ℤ) (v : Fin G.numV) (q : ℚ) :
    (Fin G.numV → ℤ) × ℤ :=
  let delta (e : Fin G.numE) : ℤ := if G.src e = v then 1 else if G.dst e = v then -1 else 0
  (fun j ↦ s * (q.den : ℤ) * ∑ e : Fin G.numE,
      delta e * polyBInt G e *
        ((if j = G.dst e then (1 : ℤ) else 0) - if j = G.src e then 1 else 0),
   s * qSignedNum q * (gDENat G : ℤ))

private noncomputable def polyRow (G : RatNetworkInput)
    (F : AlphaForest (Fin G.numV) (Fin G.numE))
    (sideE : Fin G.numE → Bool) (sideV : Fin G.numV → Bool)
    (r : Fin (2 + 4 * G.numE + 4 * G.numV)) : (Fin G.numV → ℤ) × ℤ :=
  if hr0 : r.1 = 0 then (Pi.single ⟨0, G.numV_pos⟩ 1, 0)
  else if hr1 : r.1 = 1 then (-Pi.single ⟨0, G.numV_pos⟩ 1, 0)
  else if hrE : r.1 < 2 + 4 * G.numE then
    have hidx : (r.1 - 2) / 4 < G.numE := div4_lt (by omega) hrE
    let e : Fin G.numE := ⟨(r.1 - 2) / 4, hidx⟩
    let kind := (r.1 - 2) % 4
    if kind = 0 then
      match G.fLower e with | ⊥ => (0, 0) | (q : ℚ) => polyEdgeRow G (-1) e q
    else if kind = 1 then
      match G.fUpper e with | ⊤ => (0, 0) | (q : ℚ) => polyEdgeRow G 1 e q
    else if e ∈ F.edgeSet then
      let s : ℤ := if kind = 2 then 1 else -1
      if !(sideE e) then
        match G.fLower e with | ⊥ => (0, 0) | (q : ℚ) => polyEdgeRow G s e q
      else
        match G.fUpper e with | ⊤ => (0, 0) | (q : ℚ) => polyEdgeRow G s e q
    else (0, 0)
  else
    have hidx : (r.1 - (2 + 4 * G.numE)) / 4 < G.numV :=
      div4_lt (by omega) (by have := r.isLt; omega)
    let v : Fin G.numV := ⟨(r.1 - (2 + 4 * G.numE)) / 4, hidx⟩
    let kind := (r.1 - (2 + 4 * G.numE)) % 4
    if kind = 0 then
      match G.pLower v with | ⊥ => (0, 0) | (q : ℚ) => polyVertRow G (-1) v q
    else if kind = 1 then
      match G.pUpper v with | ⊤ => (0, 0) | (q : ℚ) => polyVertRow G 1 v q
    else if v ∈ F.vertexSet then
      let s : ℤ := if kind = 2 then 1 else -1
      if !(sideV v) then
        match G.pLower v with | ⊥ => (0, 0) | (q : ℚ) => polyVertRow G s v q
      else
        match G.pUpper v with | ⊤ => (0, 0) | (q : ℚ) => polyVertRow G s v q
    else (0, 0)

private lemma polyRow_edge_zero (G : RatNetworkInput) (F : AlphaForest (Fin G.numV) (Fin G.numE))
    (sideE : Fin G.numE → Bool) (sideV : Fin G.numV → Bool) (e : Fin G.numE)
    (hr : 2 + 4 * e.1 + 0 < 2 + 4 * G.numE + 4 * G.numV) :
    polyRow G F sideE sideV ⟨2 + 4 * e.1 + 0, hr⟩ =
      match G.fLower e with | ⊥ => (0, 0) | (q : ℚ) => polyEdgeRow G (-1) e q := by
  have hltE : 2 + 4 * e.1 + 0 < 2 + 4 * G.numE := by have := e.isLt; omega
  have hmod : (2 + 4 * e.1 + 0 - 2) % 4 = 0 := mul4_add_sub_mod 2 e.1 (by omega)
  have he : (⟨(2 + 4 * e.1 + 0 - 2) / 4, div4_lt (by omega) hltE⟩ : Fin G.numE) = e :=
    Fin.ext (mul4_add_sub_div 2 e.1 (by omega))
  dsimp only [polyRow]
  simp only [show (2 + 4 * e.1 + 0 : ℕ) ≠ 0 by omega, show (2 + 4 * e.1 + 0 : ℕ) ≠ 1 by omega,
    hltE, hmod, he, ↓reduceIte, ↓reduceDIte]

private lemma polyRow_edge_one (G : RatNetworkInput) (F : AlphaForest (Fin G.numV) (Fin G.numE))
    (sideE : Fin G.numE → Bool) (sideV : Fin G.numV → Bool) (e : Fin G.numE)
    (hr : 2 + 4 * e.1 + 1 < 2 + 4 * G.numE + 4 * G.numV) :
    polyRow G F sideE sideV ⟨2 + 4 * e.1 + 1, hr⟩ =
      match G.fUpper e with | ⊤ => (0, 0) | (q : ℚ) => polyEdgeRow G 1 e q := by
  have hltE : 2 + 4 * e.1 + 1 < 2 + 4 * G.numE := by have := e.isLt; omega
  have hmod : (2 + 4 * e.1 + 1 - 2) % 4 = 1 := mul4_add_sub_mod 2 e.1 (by omega)
  have he : (⟨(2 + 4 * e.1 + 1 - 2) / 4, div4_lt (by omega) hltE⟩ : Fin G.numE) = e :=
    Fin.ext (mul4_add_sub_div 2 e.1 (by omega))
  dsimp only [polyRow]
  simp only [show (2 + 4 * e.1 + 1 : ℕ) ≠ 0 by omega, show (2 + 4 * e.1 + 1 : ℕ) ≠ 1 by omega,
    hltE, hmod, he, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, ↓reduceDIte]

private lemma polyRow_edge_two (G : RatNetworkInput) (F : AlphaForest (Fin G.numV) (Fin G.numE))
    (sideE : Fin G.numE → Bool) (sideV : Fin G.numV → Bool) (e : Fin G.numE)
    (he : e ∈ F.edgeSet) (hr : 2 + 4 * e.1 + 2 < 2 + 4 * G.numE + 4 * G.numV) :
    polyRow G F sideE sideV ⟨2 + 4 * e.1 + 2, hr⟩ =
      if !(sideE e) then
        match G.fLower e with | ⊥ => (0, 0) | (q : ℚ) => polyEdgeRow G 1 e q
      else
        match G.fUpper e with | ⊤ => (0, 0) | (q : ℚ) => polyEdgeRow G 1 e q := by
  have hltE : 2 + 4 * e.1 + 2 < 2 + 4 * G.numE := by have := e.isLt; omega
  have hmod : (2 + 4 * e.1 + 2 - 2) % 4 = 2 := mul4_add_sub_mod 2 e.1 (by omega)
  have he' : (⟨(2 + 4 * e.1 + 2 - 2) / 4, div4_lt (by omega) hltE⟩ : Fin G.numE) = e :=
    Fin.ext (mul4_add_sub_div 2 e.1 (by omega))
  dsimp only [polyRow]
  simp only [show (2 + 4 * e.1 + 2 : ℕ) ≠ 0 by omega, show (2 + 4 * e.1 + 2 : ℕ) ≠ 1 by omega,
    hltE, hmod, he', he, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
    ↓reduceIte, ↓reduceDIte]

private lemma polyRow_edge_three (G : RatNetworkInput) (F : AlphaForest (Fin G.numV) (Fin G.numE))
    (sideE : Fin G.numE → Bool) (sideV : Fin G.numV → Bool) (e : Fin G.numE)
    (he : e ∈ F.edgeSet) (hr : 2 + 4 * e.1 + 3 < 2 + 4 * G.numE + 4 * G.numV) :
    polyRow G F sideE sideV ⟨2 + 4 * e.1 + 3, hr⟩ =
      if !(sideE e) then
        match G.fLower e with | ⊥ => (0, 0) | (q : ℚ) => polyEdgeRow G (-1) e q
      else
        match G.fUpper e with | ⊤ => (0, 0) | (q : ℚ) => polyEdgeRow G (-1) e q := by
  have hltE : 2 + 4 * e.1 + 3 < 2 + 4 * G.numE := by have := e.isLt; omega
  have hmod : (2 + 4 * e.1 + 3 - 2) % 4 = 3 := mul4_add_sub_mod 2 e.1 (by omega)
  have he' : (⟨(2 + 4 * e.1 + 3 - 2) / 4, div4_lt (by omega) hltE⟩ : Fin G.numE) = e :=
    Fin.ext (mul4_add_sub_div 2 e.1 (by omega))
  dsimp only [polyRow]
  simp only [show (2 + 4 * e.1 + 3 : ℕ) ≠ 0 by omega, show (2 + 4 * e.1 + 3 : ℕ) ≠ 1 by omega,
    hltE, hmod, he', he, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
    show (3 : ℕ) ≠ 2 by omega, ↓reduceIte, ↓reduceDIte]

private lemma polyRow_vert_zero (G : RatNetworkInput) (F : AlphaForest (Fin G.numV) (Fin G.numE))
    (sideE : Fin G.numE → Bool) (sideV : Fin G.numV → Bool) (v : Fin G.numV)
    (hr : 2 + 4 * G.numE + 4 * v.1 + 0 < 2 + 4 * G.numE + 4 * G.numV) :
    polyRow G F sideE sideV ⟨2 + 4 * G.numE + 4 * v.1 + 0, hr⟩ =
      match G.pLower v with | ⊥ => (0, 0) | (q : ℚ) => polyVertRow G (-1) v q := by
  have hgeE : ¬ (2 + 4 * G.numE + 4 * v.1 + 0 < 2 + 4 * G.numE) := by omega
  have hmod : (2 + 4 * G.numE + 4 * v.1 + 0 - (2 + 4 * G.numE)) % 4 = 0 :=
    mul4_add_sub_mod (2 + 4 * G.numE) v.1 (by omega)
  have hv : (⟨(2 + 4 * G.numE + 4 * v.1 + 0 - (2 + 4 * G.numE)) / 4,
      div4_lt (by omega) hr⟩ : Fin G.numV) = v :=
    Fin.ext (mul4_add_sub_div (2 + 4 * G.numE) v.1 (by omega))
  dsimp only [polyRow]
  simp only [show (2 + 4 * G.numE + 4 * v.1 + 0 : ℕ) ≠ 0 by omega,
    show (2 + 4 * G.numE + 4 * v.1 + 0 : ℕ) ≠ 1 by omega,
    hgeE, hmod, hv, ↓reduceIte, ↓reduceDIte]

private lemma polyRow_vert_one (G : RatNetworkInput) (F : AlphaForest (Fin G.numV) (Fin G.numE))
    (sideE : Fin G.numE → Bool) (sideV : Fin G.numV → Bool) (v : Fin G.numV)
    (hr : 2 + 4 * G.numE + 4 * v.1 + 1 < 2 + 4 * G.numE + 4 * G.numV) :
    polyRow G F sideE sideV ⟨2 + 4 * G.numE + 4 * v.1 + 1, hr⟩ =
      match G.pUpper v with | ⊤ => (0, 0) | (q : ℚ) => polyVertRow G 1 v q := by
  have hgeE : ¬ (2 + 4 * G.numE + 4 * v.1 + 1 < 2 + 4 * G.numE) := by omega
  have hmod : (2 + 4 * G.numE + 4 * v.1 + 1 - (2 + 4 * G.numE)) % 4 = 1 :=
    mul4_add_sub_mod (2 + 4 * G.numE) v.1 (by omega)
  have hv : (⟨(2 + 4 * G.numE + 4 * v.1 + 1 - (2 + 4 * G.numE)) / 4,
      div4_lt (by omega) hr⟩ : Fin G.numV) = v :=
    Fin.ext (mul4_add_sub_div (2 + 4 * G.numE) v.1 (by omega))
  dsimp only [polyRow]
  simp only [show (2 + 4 * G.numE + 4 * v.1 + 1 : ℕ) ≠ 0 by omega,
    show (2 + 4 * G.numE + 4 * v.1 + 1 : ℕ) ≠ 1 by omega,
    hgeE, hmod, hv, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, ↓reduceDIte]

private lemma polyRow_vert_two (G : RatNetworkInput) (F : AlphaForest (Fin G.numV) (Fin G.numE))
    (sideE : Fin G.numE → Bool) (sideV : Fin G.numV → Bool) (v : Fin G.numV)
    (hv : v ∈ F.vertexSet) (hr : 2 + 4 * G.numE + 4 * v.1 + 2 < 2 + 4 * G.numE + 4 * G.numV) :
    polyRow G F sideE sideV ⟨2 + 4 * G.numE + 4 * v.1 + 2, hr⟩ =
      if !(sideV v) then
        match G.pLower v with | ⊥ => (0, 0) | (q : ℚ) => polyVertRow G 1 v q
      else
        match G.pUpper v with | ⊤ => (0, 0) | (q : ℚ) => polyVertRow G 1 v q := by
  have hgeE : ¬ (2 + 4 * G.numE + 4 * v.1 + 2 < 2 + 4 * G.numE) := by omega
  have hmod : (2 + 4 * G.numE + 4 * v.1 + 2 - (2 + 4 * G.numE)) % 4 = 2 :=
    mul4_add_sub_mod (2 + 4 * G.numE) v.1 (by omega)
  have hv' : (⟨(2 + 4 * G.numE + 4 * v.1 + 2 - (2 + 4 * G.numE)) / 4,
      div4_lt (by omega) hr⟩ : Fin G.numV) = v :=
    Fin.ext (mul4_add_sub_div (2 + 4 * G.numE) v.1 (by omega))
  dsimp only [polyRow]
  simp only [show (2 + 4 * G.numE + 4 * v.1 + 2 : ℕ) ≠ 0 by omega,
    show (2 + 4 * G.numE + 4 * v.1 + 2 : ℕ) ≠ 1 by omega,
    hgeE, hmod, hv', hv, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
    ↓reduceIte, ↓reduceDIte]

private lemma polyRow_vert_three (G : RatNetworkInput) (F : AlphaForest (Fin G.numV) (Fin G.numE))
    (sideE : Fin G.numE → Bool) (sideV : Fin G.numV → Bool) (v : Fin G.numV)
    (hv : v ∈ F.vertexSet) (hr : 2 + 4 * G.numE + 4 * v.1 + 3 < 2 + 4 * G.numE + 4 * G.numV) :
    polyRow G F sideE sideV ⟨2 + 4 * G.numE + 4 * v.1 + 3, hr⟩ =
      if !(sideV v) then
        match G.pLower v with | ⊥ => (0, 0) | (q : ℚ) => polyVertRow G (-1) v q
      else
        match G.pUpper v with | ⊤ => (0, 0) | (q : ℚ) => polyVertRow G (-1) v q := by
  have hgeE : ¬ (2 + 4 * G.numE + 4 * v.1 + 3 < 2 + 4 * G.numE) := by omega
  have hmod : (2 + 4 * G.numE + 4 * v.1 + 3 - (2 + 4 * G.numE)) % 4 = 3 :=
    mul4_add_sub_mod (2 + 4 * G.numE) v.1 (by omega)
  have hv' : (⟨(2 + 4 * G.numE + 4 * v.1 + 3 - (2 + 4 * G.numE)) / 4,
      div4_lt (by omega) hr⟩ : Fin G.numV) = v :=
    Fin.ext (mul4_add_sub_div (2 + 4 * G.numE) v.1 (by omega))
  dsimp only [polyRow]
  simp only [show (2 + 4 * G.numE + 4 * v.1 + 3 : ℕ) ≠ 0 by omega,
    show (2 + 4 * G.numE + 4 * v.1 + 3 : ℕ) ≠ 1 by omega,
    hgeE, hmod, hv', hv, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
    show (3 : ℕ) ≠ 2 by omega, ↓reduceIte, ↓reduceDIte]

private lemma g_b_num_le_two_pow (G : RatNetworkInput) (e : Fin G.numE) :
    (G.b e).num.natAbs ≤ 2 ^ (encodeRatNetworkInput G).length := by
  have h := token_le_two_pow G (2 + 13 * e.1 + 3)
  rw [ratNetworkTokens_get_edge_slice G e 3 (by omega)] at h
  simpa [edgeTokens_def, ratTokens_def] using h

private lemma g_b_den_le_two_pow (G : RatNetworkInput) (e : Fin G.numE) :
    (G.b e).den ≤ 2 ^ (encodeRatNetworkInput G).length := by
  have h := token_le_two_pow G (2 + 13 * e.1 + 4)
  rw [ratNetworkTokens_get_edge_slice G e 4 (by omega)] at h
  simpa [edgeTokens_def, ratTokens_def] using h

private lemma g_fLower_le_two_pow (G : RatNetworkInput) (e : Fin G.numE) (q : ℚ)
    (hq : G.fLower e = (q : WithBot ℚ)) :
    q.num.natAbs ≤ 2 ^ (encodeRatNetworkInput G).length ∧
      q.den ≤ 2 ^ (encodeRatNetworkInput G).length := by
  have h1 := token_le_two_pow G (2 + 13 * e.1 + 7)
  have h2 := token_le_two_pow G (2 + 13 * e.1 + 8)
  rw [ratNetworkTokens_get_edge_slice G e 7 (by omega), edgeTokens_def, hq] at h1
  rw [ratNetworkTokens_get_edge_slice G e 8 (by omega), edgeTokens_def, hq] at h2
  simp only [ratTokens_def, withBotRatTokens_coe, List.cons_append, List.nil_append,
    List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some] at h1 h2
  exact ⟨h1, h2⟩

private lemma g_fUpper_le_two_pow (G : RatNetworkInput) (e : Fin G.numE) (q : ℚ)
    (hq : G.fUpper e = (q : WithTop ℚ)) :
    q.num.natAbs ≤ 2 ^ (encodeRatNetworkInput G).length ∧
      q.den ≤ 2 ^ (encodeRatNetworkInput G).length := by
  have hlen : ([(G.src e).1, (G.dst e).1] ++ ratTokens (G.b e) ++
      withBotRatTokens (G.fLower e)).length = 9 := by
    simp [ratTokens_length, withBotRatTokens_length]
  have h1 := token_le_two_pow G (2 + 13 * e.1 + 11)
  have h2 := token_le_two_pow G (2 + 13 * e.1 + 12)
  rw [ratNetworkTokens_get_edge_slice G e 11 (by omega), edgeTokens_def,
    List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, hq] at h1
  rw [ratNetworkTokens_get_edge_slice G e 12 (by omega), edgeTokens_def,
    List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, hq] at h2
  simp only [withTopRatTokens_coe, ratTokens_def, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.getD_some] at h1 h2
  exact ⟨h1, h2⟩

private lemma g_pLower_le_two_pow (G : RatNetworkInput) (v : Fin G.numV) (q : ℚ)
    (hq : G.pLower v = (q : WithBot ℚ)) :
    q.num.natAbs ≤ 2 ^ (encodeRatNetworkInput G).length ∧
      q.den ≤ 2 ^ (encodeRatNetworkInput G).length := by
  have h1 := token_le_two_pow G (2 + 13 * G.numE + 8 * v.1 + 2)
  have h2 := token_le_two_pow G (2 + 13 * G.numE + 8 * v.1 + 3)
  rw [ratNetworkTokens_get_vertex_slice G v 2 (by omega), vertexTokens_def, hq] at h1
  rw [ratNetworkTokens_get_vertex_slice G v 3 (by omega), vertexTokens_def, hq] at h2
  simp only [withBotRatTokens_coe, ratTokens_def, List.cons_append, List.getD_eq_getElem?_getD,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at h1 h2
  exact ⟨h1, h2⟩

private lemma g_pUpper_le_two_pow (G : RatNetworkInput) (v : Fin G.numV) (q : ℚ)
    (hq : G.pUpper v = (q : WithTop ℚ)) :
    q.num.natAbs ≤ 2 ^ (encodeRatNetworkInput G).length ∧
      q.den ≤ 2 ^ (encodeRatNetworkInput G).length := by
  have hlen : (withBotRatTokens (G.pLower v)).length = 4 := withBotRatTokens_length _
  have h1 := token_le_two_pow G (2 + 13 * G.numE + 8 * v.1 + 6)
  have h2 := token_le_two_pow G (2 + 13 * G.numE + 8 * v.1 + 7)
  rw [ratNetworkTokens_get_vertex_slice G v 6 (by omega), vertexTokens_def,
    List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, hq] at h1
  rw [ratNetworkTokens_get_vertex_slice G v 7 (by omega), vertexTokens_def,
    List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, hq] at h2
  simp only [withTopRatTokens_coe, ratTokens_def, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.getD_some] at h1 h2
  exact ⟨h1, h2⟩

private lemma polyEdgeRow_bd (G : RatNetworkInput) (s : ℤ) (hs : s.natAbs ≤ 1)
    (e : Fin G.numE) (q : ℚ)
    (hq : q.num.natAbs ≤ 2 ^ (encodeRatNetworkInput G).length ∧
      q.den ≤ 2 ^ (encodeRatNetworkInput G).length) :
    let K := 2 ^ (4 * (encodeRatNetworkInput G).length)
    (∀ j, ((polyEdgeRow G s e q).1 j).natAbs ≤ K) ∧ ((polyEdgeRow G s e q).2).natAbs ≤ K := by
  let L := (encodeRatNetworkInput G).length
  let K := 2 ^ (4 * L)
  have h2L : (2 ^ L) * (2 ^ L) ≤ K := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  constructor
  · intro j
    dsimp only [polyEdgeRow]
    by_cases hd : j = G.dst e
    · subst hd
      simp only [(G.noLoop e).symm, ↓reduceIte, add_zero, Int.natAbs_mul, Int.natAbs_natCast]
      calc s.natAbs * ((G.b e).num.natAbs * q.den)
          ≤ 1 * (2 ^ L * 2 ^ L) := Nat.mul_le_mul hs (Nat.mul_le_mul (g_b_num_le_two_pow G e) hq.2)
        _ ≤ K := by simpa using h2L
    · by_cases hsrc : j = G.src e
      · subst hsrc
        simp only [G.noLoop e, ↓reduceIte, zero_add, Int.natAbs_mul, Int.natAbs_neg,
          Int.natAbs_natCast]
        calc s.natAbs * ((G.b e).num.natAbs * q.den)
            ≤ 1 * (2 ^ L * 2 ^ L) :=
              Nat.mul_le_mul hs (Nat.mul_le_mul (g_b_num_le_two_pow G e) hq.2)
          _ ≤ K := by simpa using h2L
      · simp [hd, hsrc]
  · dsimp only [polyEdgeRow]
    simp only [Int.natAbs_mul, Int.natAbs_natCast, qSignedNum_natAbs]
    calc s.natAbs * q.num.natAbs * (G.b e).den
        ≤ 1 * 2 ^ L * 2 ^ L := Nat.mul_le_mul (Nat.mul_le_mul hs hq.1) (g_b_den_le_two_pow G e)
      _ ≤ K := by simpa using h2L

private lemma polyVertRow_bd (G : RatNetworkInput) (s : ℤ) (hs : s.natAbs ≤ 1)
    (v : Fin G.numV) (q : ℚ)
    (hq : q.num.natAbs ≤ 2 ^ (encodeRatNetworkInput G).length ∧
      q.den ≤ 2 ^ (encodeRatNetworkInput G).length) :
    let K := 2 ^ (4 * (encodeRatNetworkInput G).length)
    (∀ j, ((polyVertRow G s v q).1 j).natAbs ≤ K) ∧ ((polyVertRow G s v q).2).natAbs ≤ K := by
  let L := (encodeRatNetworkInput G).length
  let K := 2 ^ (4 * L)
  have hdE_le : gDENat G ≤ 2 ^ L := by rw [gDENat_def]; exact prod_edge_den_le_two_pow G
  have h2L : (2 ^ L) * (2 ^ L) ≤ K := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have h3L_numE : G.numE * (2 ^ L * (2 ^ L * 2 ^ L)) ≤ K := by
    have hnE : G.numE ≤ 2 ^ L :=
      (numV_and_numE_le_length_encodeRatNetworkInput G).2.trans (nat_le_two_pow_self L)
    calc G.numE * (2 ^ L * (2 ^ L * 2 ^ L))
        ≤ 2 ^ L * (2 ^ L * (2 ^ L * 2 ^ L)) := Nat.mul_le_mul_right _ hnE
      _ = 2 ^ (4 * L) := by ring
  constructor
  · intro j
    dsimp only [polyVertRow]
    simp only [Int.natAbs_mul, Int.natAbs_natCast]
    have hsum : (∑ e : Fin G.numE,
        (if G.src e = v then (1 : ℤ) else if G.dst e = v then -1 else 0) * polyBInt G e *
        ((if j = G.dst e then (1 : ℤ) else 0) - if j = G.src e then 1 else 0)).natAbs ≤
        G.numE * (2 ^ L * 2 ^ L) := by
      refine (Int.natAbs_sum_le _ _).trans ?_
      calc ∑ e : Fin G.numE, ((if G.src e = v then (1 : ℤ) else
              if G.dst e = v then -1 else 0) * polyBInt G e *
            ((if j = G.dst e then (1 : ℤ) else 0) - if j = G.src e then 1 else 0)).natAbs
          ≤ ∑ _e : Fin G.numE, 2 ^ L * 2 ^ L := Finset.sum_le_sum fun e _ ↦ by
            have h1 : (if G.src e = v then (1 : ℤ) else
                if G.dst e = v then -1 else 0).natAbs ≤ 1 := by
              split_ifs <;> decide
            have h2 : ((if j = G.dst e then (1 : ℤ) else 0) -
                if j = G.src e then 1 else 0).natAbs ≤ 1 := by
              by_cases hd : j = G.dst e
              · subst hd; simp [(G.noLoop e).symm]
              · by_cases hsrc : j = G.src e
                · subst hsrc; simp [G.noLoop e]
                · simp [hd, hsrc]
            have h3 : (polyBInt G e).natAbs ≤ 2 ^ L * 2 ^ L := by
              simp only [polyBInt, Int.natAbs_mul, Int.natAbs_natCast]
              exact Nat.mul_le_mul (g_b_num_le_two_pow G e) ((Nat.div_le_self _ _).trans hdE_le)
            rw [Int.natAbs_mul, Int.natAbs_mul]
            calc _ ≤ 1 * (2 ^ L * 2 ^ L) * 1 :=
                  Nat.mul_le_mul (Nat.mul_le_mul h1 h3) h2
              _ = 2 ^ L * 2 ^ L := by ring
        _ = G.numE * (2 ^ L * 2 ^ L) := by simp
    calc s.natAbs * q.den * _
        ≤ 1 * 2 ^ L * (G.numE * (2 ^ L * 2 ^ L)) :=
          Nat.mul_le_mul (Nat.mul_le_mul hs hq.2) hsum
      _ = G.numE * (2 ^ L * (2 ^ L * 2 ^ L)) := by ring
      _ ≤ K := h3L_numE
  · dsimp only [polyVertRow]
    simp only [Int.natAbs_mul, Int.natAbs_natCast, qSignedNum_natAbs]
    calc s.natAbs * q.num.natAbs * gDENat G
        ≤ 1 * 2 ^ L * 2 ^ L := Nat.mul_le_mul (Nat.mul_le_mul hs hq.1) hdE_le
      _ ≤ K := by simpa using h2L

private lemma polyRow_edge_inactive (G : RatNetworkInput)
    (F : AlphaForest (Fin G.numV) (Fin G.numE))
    (sideE : Fin G.numE → Bool) (sideV : Fin G.numV → Bool) (e : Fin G.numE)
    (he : e ∉ F.edgeSet) {k : ℕ} (hk23 : k = 2 ∨ k = 3)
    (hr : 2 + 4 * e.1 + k < 2 + 4 * G.numE + 4 * G.numV) :
    polyRow G F sideE sideV ⟨2 + 4 * e.1 + k, hr⟩ = (0, 0) := by
  have hk4 : k < 4 := by rcases hk23 with rfl | rfl <;> omega
  have hltE : 2 + 4 * e.1 + k < 2 + 4 * G.numE := by have := e.isLt; omega
  have hk0 : (2 + 4 * e.1 + k - 2) % 4 ≠ 0 := by
    rw [mul4_add_sub_mod 2 e.1 hk4]; rcases hk23 with rfl | rfl <;> omega
  have hk1 : (2 + 4 * e.1 + k - 2) % 4 ≠ 1 := by
    rw [mul4_add_sub_mod 2 e.1 hk4]; rcases hk23 with rfl | rfl <;> omega
  have he' : (⟨(2 + 4 * e.1 + k - 2) / 4, div4_lt (by omega) hltE⟩ : Fin G.numE) = e :=
    Fin.ext (mul4_add_sub_div 2 e.1 hk4)
  dsimp only [polyRow]
  simp only [show (2 + 4 * e.1 + k : ℕ) ≠ 0 by omega, show (2 + 4 * e.1 + k : ℕ) ≠ 1 by omega,
    hltE, hk0, hk1, he', he, ↓reduceIte, ↓reduceDIte]

private lemma polyRow_vert_inactive (G : RatNetworkInput)
    (F : AlphaForest (Fin G.numV) (Fin G.numE))
    (sideE : Fin G.numE → Bool) (sideV : Fin G.numV → Bool) (v : Fin G.numV)
    (hv : v ∉ F.vertexSet) {k : ℕ} (hk23 : k = 2 ∨ k = 3)
    (hr : 2 + 4 * G.numE + 4 * v.1 + k < 2 + 4 * G.numE + 4 * G.numV) :
    polyRow G F sideE sideV ⟨2 + 4 * G.numE + 4 * v.1 + k, hr⟩ = (0, 0) := by
  have hk4 : k < 4 := by rcases hk23 with rfl | rfl <;> omega
  have hgeE : ¬ (2 + 4 * G.numE + 4 * v.1 + k < 2 + 4 * G.numE) := by omega
  have hk0 : (2 + 4 * G.numE + 4 * v.1 + k - (2 + 4 * G.numE)) % 4 ≠ 0 := by
    rw [mul4_add_sub_mod (2 + 4 * G.numE) v.1 hk4]; rcases hk23 with rfl | rfl <;> omega
  have hk1 : (2 + 4 * G.numE + 4 * v.1 + k - (2 + 4 * G.numE)) % 4 ≠ 1 := by
    rw [mul4_add_sub_mod (2 + 4 * G.numE) v.1 hk4]; rcases hk23 with rfl | rfl <;> omega
  have hv' : (⟨(2 + 4 * G.numE + 4 * v.1 + k - (2 + 4 * G.numE)) / 4,
      div4_lt (by omega) hr⟩ : Fin G.numV) = v :=
    Fin.ext (mul4_add_sub_div (2 + 4 * G.numE) v.1 hk4)
  dsimp only [polyRow]
  simp only [show (2 + 4 * G.numE + 4 * v.1 + k : ℕ) ≠ 0 by omega,
    show (2 + 4 * G.numE + 4 * v.1 + k : ℕ) ≠ 1 by omega,
    hgeE, hk0, hk1, hv', hv, ↓reduceIte, ↓reduceDIte]

private lemma polyRow_bd (G : RatNetworkInput) (F : AlphaForest (Fin G.numV) (Fin G.numE))
    (sideE : Fin G.numE → Bool) (sideV : Fin G.numV → Bool)
    (r : Fin (2 + 4 * G.numE + 4 * G.numV)) :
    let K := 2 ^ (4 * (encodeRatNetworkInput G).length)
    (∀ j, ((polyRow G F sideE sideV r).1 j).natAbs ≤ K) ∧
      ((polyRow G F sideE sideV r).2).natAbs ≤ K := by
  have hK : 1 ≤ 2 ^ (4 * (encodeRatNetworkInput G).length) := Nat.one_le_pow _ 2 (by decide)
  by_cases hr0 : r.1 = 0
  · have hrow : polyRow G F sideE sideV r = (Pi.single ⟨0, G.numV_pos⟩ 1, 0) := by
      dsimp only [polyRow]; simp [hr0]
    rw [hrow]
    exact ⟨fun j ↦ by by_cases hj : j = ⟨0, G.numV_pos⟩ <;> simp [hj, hK], by simp⟩
  · by_cases hr1 : r.1 = 1
    · have hrow : polyRow G F sideE sideV r = (-Pi.single ⟨0, G.numV_pos⟩ 1, 0) := by
        dsimp only [polyRow]; simp [hr1]
      rw [hrow]
      exact ⟨fun j ↦ by by_cases hj : j = ⟨0, G.numV_pos⟩ <;> simp [hj, hK], by simp⟩
    · by_cases hrE : r.1 < 2 + 4 * G.numE
      · set e : Fin G.numE := ⟨(r.1 - 2) / 4, div4_lt (by omega) hrE⟩
        have hdiv : r.1 = 2 + 4 * e.1 + (r.1 - 2) % 4 :=
          eq_add_mul4_div_mod (a := 2) (b := r.1) (by omega)
        by_cases hk0 : (r.1 - 2) % 4 = 0
        · have hr_eq : r = ⟨2 + 4 * e.1 + 0, by have := e.isLt; omega⟩ :=
            Fin.ext (show r.1 = 2 + 4 * e.1 + 0 by omega)
          rw [hr_eq, polyRow_edge_zero]
          cases hfl : G.fLower e with
          | bot => exact ⟨fun _ ↦ by simp, by simp⟩
          | coe q => exact polyEdgeRow_bd G (-1) (by decide) e q (g_fLower_le_two_pow G e q hfl)
        · by_cases hk1 : (r.1 - 2) % 4 = 1
          · have hr_eq : r = ⟨2 + 4 * e.1 + 1, by have := e.isLt; omega⟩ :=
              Fin.ext (show r.1 = 2 + 4 * e.1 + 1 by omega)
            rw [hr_eq, polyRow_edge_one]
            cases hfu : G.fUpper e with
            | top => exact ⟨fun _ ↦ by simp, by simp⟩
            | coe q => exact polyEdgeRow_bd G 1 (by decide) e q (g_fUpper_le_two_pow G e q hfu)
          · by_cases heF : e ∈ F.edgeSet
            · by_cases hk2 : (r.1 - 2) % 4 = 2
              · have hr_eq : r = ⟨2 + 4 * e.1 + 2, by have := e.isLt; omega⟩ :=
                  Fin.ext (show r.1 = 2 + 4 * e.1 + 2 by omega)
                rw [hr_eq, polyRow_edge_two G F sideE sideV e heF]
                by_cases hs : sideE e = true
                · simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  cases hfu : G.fUpper e with
                  | top => exact ⟨fun _ ↦ by simp, by simp⟩
                  | coe q =>
                    exact polyEdgeRow_bd G 1 (by decide) e q (g_fUpper_le_two_pow G e q hfu)
                · have hsf : sideE e = false := Bool.eq_false_iff.mpr hs
                  simp only [hsf, Bool.not_false, ↓reduceIte]
                  cases hfl : G.fLower e with
                  | bot => exact ⟨fun _ ↦ by simp, by simp⟩
                  | coe q =>
                    exact polyEdgeRow_bd G 1 (by decide) e q (g_fLower_le_two_pow G e q hfl)
              · have hk3 : (r.1 - 2) % 4 = 3 := by omega
                have hr_eq : r = ⟨2 + 4 * e.1 + 3, by have := e.isLt; omega⟩ :=
                  Fin.ext (show r.1 = 2 + 4 * e.1 + 3 by omega)
                rw [hr_eq, polyRow_edge_three G F sideE sideV e heF]
                by_cases hs : sideE e = true
                · simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  cases hfu : G.fUpper e with
                  | top => exact ⟨fun _ ↦ by simp, by simp⟩
                  | coe q =>
                    exact polyEdgeRow_bd G (-1) (by decide) e q (g_fUpper_le_two_pow G e q hfu)
                · have hsf : sideE e = false := Bool.eq_false_iff.mpr hs
                  simp only [hsf, Bool.not_false, ↓reduceIte]
                  cases hfl : G.fLower e with
                  | bot => exact ⟨fun _ ↦ by simp, by simp⟩
                  | coe q =>
                    exact polyEdgeRow_bd G (-1) (by decide) e q (g_fLower_le_two_pow G e q hfl)
            · have hk23 : (r.1 - 2) % 4 = 2 ∨ (r.1 - 2) % 4 = 3 := by omega
              have hr_eq : r = ⟨2 + 4 * e.1 + (r.1 - 2) % 4, by have := e.isLt; omega⟩ :=
                Fin.ext hdiv
              rw [hr_eq, polyRow_edge_inactive G F sideE sideV e heF hk23]
              exact ⟨fun _ ↦ by simp, by simp⟩
      · set v : Fin G.numV :=
          ⟨(r.1 - (2 + 4 * G.numE)) / 4, div4_lt (by omega) (by have := r.isLt; omega)⟩
        have hdiv : r.1 = (2 + 4 * G.numE) + 4 * v.1 + (r.1 - (2 + 4 * G.numE)) % 4 :=
          eq_add_mul4_div_mod (a := 2 + 4 * G.numE) (b := r.1) (by omega)
        by_cases hk0 : (r.1 - (2 + 4 * G.numE)) % 4 = 0
        · have hr_eq : r = ⟨2 + 4 * G.numE + 4 * v.1 + 0, by have := v.isLt; omega⟩ :=
            Fin.ext (show r.1 = 2 + 4 * G.numE + 4 * v.1 + 0 by omega)
          rw [hr_eq, polyRow_vert_zero]
          cases hpl : G.pLower v with
          | bot => exact ⟨fun _ ↦ by simp, by simp⟩
          | coe q => exact polyVertRow_bd G (-1) (by decide) v q (g_pLower_le_two_pow G v q hpl)
        · by_cases hk1 : (r.1 - (2 + 4 * G.numE)) % 4 = 1
          · have hr_eq : r = ⟨2 + 4 * G.numE + 4 * v.1 + 1, by have := v.isLt; omega⟩ :=
              Fin.ext (show r.1 = 2 + 4 * G.numE + 4 * v.1 + 1 by omega)
            rw [hr_eq, polyRow_vert_one]
            cases hpu : G.pUpper v with
            | top => exact ⟨fun _ ↦ by simp, by simp⟩
            | coe q => exact polyVertRow_bd G 1 (by decide) v q (g_pUpper_le_two_pow G v q hpu)
          · by_cases hvF : v ∈ F.vertexSet
            · by_cases hk2 : (r.1 - (2 + 4 * G.numE)) % 4 = 2
              · have hr_eq : r = ⟨2 + 4 * G.numE + 4 * v.1 + 2, by have := v.isLt; omega⟩ :=
                  Fin.ext (show r.1 = 2 + 4 * G.numE + 4 * v.1 + 2 by omega)
                rw [hr_eq, polyRow_vert_two G F sideE sideV v hvF]
                by_cases hs : sideV v = true
                · simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  cases hpu : G.pUpper v with
                  | top => exact ⟨fun _ ↦ by simp, by simp⟩
                  | coe q =>
                    exact polyVertRow_bd G 1 (by decide) v q (g_pUpper_le_two_pow G v q hpu)
                · have hsf : sideV v = false := Bool.eq_false_iff.mpr hs
                  simp only [hsf, Bool.not_false, ↓reduceIte]
                  cases hpl : G.pLower v with
                  | bot => exact ⟨fun _ ↦ by simp, by simp⟩
                  | coe q =>
                    exact polyVertRow_bd G 1 (by decide) v q (g_pLower_le_two_pow G v q hpl)
              · have hk3 : (r.1 - (2 + 4 * G.numE)) % 4 = 3 := by omega
                have hr_eq : r = ⟨2 + 4 * G.numE + 4 * v.1 + 3, by have := v.isLt; omega⟩ :=
                  Fin.ext (show r.1 = 2 + 4 * G.numE + 4 * v.1 + 3 by omega)
                rw [hr_eq, polyRow_vert_three G F sideE sideV v hvF]
                by_cases hs : sideV v = true
                · simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  cases hpu : G.pUpper v with
                  | top => exact ⟨fun _ ↦ by simp, by simp⟩
                  | coe q =>
                    exact polyVertRow_bd G (-1) (by decide) v q (g_pUpper_le_two_pow G v q hpu)
                · have hsf : sideV v = false := Bool.eq_false_iff.mpr hs
                  simp only [hsf, Bool.not_false, ↓reduceIte]
                  cases hpl : G.pLower v with
                  | bot => exact ⟨fun _ ↦ by simp, by simp⟩
                  | coe q =>
                    exact polyVertRow_bd G (-1) (by decide) v q (g_pLower_le_two_pow G v q hpl)
            · have hk23 : (r.1 - (2 + 4 * G.numE)) % 4 = 2 ∨ (r.1 - (2 + 4 * G.numE)) % 4 = 3 := by
                omega
              have hr_eq : r = ⟨2 + 4 * G.numE + 4 * v.1 + (r.1 - (2 + 4 * G.numE)) % 4,
                  by have := v.isLt; omega⟩ := Fin.ext hdiv
              rw [hr_eq, polyRow_vert_inactive G F sideE sideV v hvF hk23]
              exact ⟨fun _ ↦ by simp, by simp⟩

private lemma polyEdgeRow_dot_iff (G : RatNetworkInput) (s : ℤ) (e : Fin G.numE) (q : ℚ)
    (x : Fin G.numV → ℝ) :
    ((fun j ↦ ((polyEdgeRow G s e q).1 j : ℝ)) ⬝ᵥ x ≤ ((polyEdgeRow G s e q).2 : ℝ)) ↔
      (s : ℝ) * (G.b e : ℝ) * (x (G.dst e) - x (G.src e)) ≤ (s : ℝ) * (q : ℝ) := by
  have hdot : (fun j ↦ ((polyEdgeRow G s e q).1 j : ℝ)) ⬝ᵥ x =
      (s : ℝ) * ((G.b e).num.natAbs : ℝ) * (q.den : ℝ) * (x (G.dst e) - x (G.src e)) := by
    simp only [dotProduct, polyEdgeRow, Int.cast_add, Int.cast_ite, Int.cast_mul, Int.cast_neg,
      Int.cast_natCast, Int.cast_zero, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hbr := congrArg (Rat.cast : ℚ → ℝ) (rat_b_eq_nat_div G e)
  have hdp_b : ((G.b e).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (G.b e).den_pos.ne'
  have hdp_q : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
  have hpos : (0 : ℝ) < ((G.b e).den : ℝ) * (q.den : ℝ) := by positivity
  rw [hdot]
  dsimp only [polyEdgeRow]
  push_cast
  have hlhs : (s : ℝ) * ((G.b e).num.natAbs : ℝ) * (q.den : ℝ) * (x (G.dst e) - x (G.src e)) =
      (((G.b e).den : ℝ) * (q.den : ℝ)) *
        ((s : ℝ) * (G.b e : ℝ) * (x (G.dst e) - x (G.src e))) := by
    rw [← hbr]; simp only [Rat.cast_div, Rat.cast_natCast]; field_simp [hdp_b]
  have hrhs : (s : ℝ) * (qSignedNum q : ℝ) * ((G.b e).den : ℝ) =
      (((G.b e).den : ℝ) * (q.den : ℝ)) * ((s : ℝ) * (q : ℝ)) := by
    rw [← qSignedNum_cast q]; field_simp [hdp_q]
  rw [hlhs, hrhs, mul_le_mul_iff_right₀ hpos]

private lemma polyVertRow_dot_iff (G : RatNetworkInput) (s : ℤ) (v : Fin G.numV) (q : ℚ)
    (x : Fin G.numV → ℝ) :
    ((fun j ↦ ((polyVertRow G s v q).1 j : ℝ)) ⬝ᵥ x ≤ ((polyVertRow G s v q).2 : ℝ)) ↔
      (s : ℝ) * (-(G.toNetwork.incidenceMatrix *ᵥ
        (G.toNetwork.elasticityMatrixᵀ *ᵥ x)) v) ≤ (s : ℝ) * (q : ℝ) := by
  let f' := G.toNetwork.elasticityMatrixᵀ *ᵥ x
  have hdot : (fun j ↦ ((polyVertRow G s v q).1 j : ℝ)) ⬝ᵥ x =
      (s : ℝ) * (q.den : ℝ) * (gDENat G : ℝ) * (-(G.toNetwork.incidenceMatrix *ᵥ f') v) := by
    dsimp only [polyVertRow, dotProduct]
    push_cast
    have hcomm : (∑ j : Fin G.numV,
        ((s : ℝ) * (q.den : ℝ) * ∑ e : Fin G.numE,
          (if G.src e = v then (1 : ℝ) else if G.dst e = v then -1 else 0) * (polyBInt G e : ℝ) *
          ((if j = G.dst e then (1 : ℝ) else 0) - if j = G.src e then 1 else 0)) * x j) =
        (s : ℝ) * (q.den : ℝ) * ∑ e : Fin G.numE,
          (if G.src e = v then (1 : ℝ) else if G.dst e = v then -1 else 0) * (polyBInt G e : ℝ) *
          (x (G.dst e) - x (G.src e)) := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 2
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp_rw [mul_assoc, ← Finset.mul_sum]
      simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsum_eq : (∑ e : Fin G.numE,
        (if G.src e = v then (1 : ℝ) else if G.dst e = v then -1 else 0) * (polyBInt G e : ℝ) *
          (x (G.dst e) - x (G.src e))) =
        (gDENat G : ℝ) * ((∑ e : Fin G.numE, if G.src e = v then f' e else 0) -
          ∑ e : Fin G.numE, if G.dst e = v then f' e else 0) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [polyBInt_cast G e]
      have hf'e : f' e = G.toNetwork.b e * (x (G.dst e) - x (G.src e)) :=
        G.toNetwork.elasticityMatrix_transpose_mulVec_apply x e
      by_cases hs : G.src e = v
      · have hnd : G.dst e ≠ v := fun h ↦ G.noLoop e (hs.trans h.symm)
        simp [hs, hnd, hf'e]; ring
      · by_cases hd : G.dst e = v
        · simp [hs, hd, hf'e]; ring
        · simp [hs, hd]
    have hnet : -((G.toNetwork.incidenceMatrix *ᵥ f') v) =
        (∑ e : Fin G.numE, if G.src e = v then f' e else 0) -
          ∑ e : Fin G.numE, if G.dst e = v then f' e else 0 := by
      rw [← Pi.neg_apply, G.toNetwork.neg_incidenceMatrix_mulVec_apply f' v, Network.deltaOut_def,
        Network.deltaIn_def, Finset.sum_filter, Finset.sum_filter,
        RatNetworkInput.toNetwork_src, RatNetworkInput.toNetwork_dst]
    rw [hcomm, hsum_eq, hnet]
    ring
  have hdp_q : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
  have hdp_dE : (gDENat G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (gDENat_pos G))
  have hpos : (0 : ℝ) < (q.den : ℝ) * (gDENat G : ℝ) := by positivity
  rw [hdot]
  dsimp only [polyVertRow]
  push_cast
  have hlhs : (s : ℝ) * (q.den : ℝ) * (gDENat G : ℝ) * (-(G.toNetwork.incidenceMatrix *ᵥ f') v) =
      ((q.den : ℝ) * (gDENat G : ℝ)) * ((s : ℝ) * (-(G.toNetwork.incidenceMatrix *ᵥ f') v)) := by
    ring
  have hrhs : (s : ℝ) * (qSignedNum q : ℝ) * (gDENat G : ℝ) =
      ((q.den : ℝ) * (gDENat G : ℝ)) * ((s : ℝ) * (q : ℝ)) := by
    rw [← qSignedNum_cast q]; field_simp [hdp_q]
  rw [hlhs, hrhs, mul_le_mul_iff_right₀ hpos]

private lemma poly_feas_iff (G : RatNetworkInput) (F : AlphaForest (Fin G.numV) (Fin G.numE))
    (sideE : Fin G.numE → Bool) (sideV : Fin G.numV → Bool)
    (hsideE : ∀ e ∈ F.edgeSet, (if !(sideE e) then G.fLower e ≠ ⊥ else G.fUpper e ≠ ⊤))
    (hsideV : ∀ v ∈ F.vertexSet, (if !(sideV v) then G.pLower v ≠ ⊥ else G.pUpper v ≠ ⊤))
    (x : Fin G.numV → ℝ) :
    ((Matrix.of fun r j ↦ (polyRow G F sideE sideV r).1 j).map (Int.cast : ℤ → ℝ) *ᵥ x ≤
      fun r ↦ ((polyRow G F sideE sideV r).2 : ℝ)) ↔
      RatPotentialFits G F sideE sideV x := by
  let A_poly : Matrix (Fin (2 + 4 * G.numE + 4 * G.numV)) (Fin G.numV) ℤ :=
    Matrix.of fun r j ↦ (polyRow G F sideE sideV r).1 j
  let b_poly : Fin (2 + 4 * G.numE + 4 * G.numV) → ℤ :=
    fun r ↦ (polyRow G F sideE sideV r).2
  let fx := G.toNetwork.elasticityMatrixᵀ *ᵥ x
  have hfx (e : Fin G.numE) : fx e = (G.b e : ℝ) * (x (G.dst e) - x (G.src e)) :=
    G.toNetwork.elasticityMatrix_transpose_mulVec_apply x e
  have hdot_row (r : Fin (2 + 4 * G.numE + 4 * G.numV)) :
      (A_poly.map (Int.cast : ℤ → ℝ) *ᵥ x) r =
        (fun j ↦ ((polyRow G F sideE sideV r).1 j : ℝ)) ⬝ᵥ x := by
    simp [A_poly, Matrix.mulVec, dotProduct]
  constructor
  · intro hle
    have hx0 : x ⟨0, G.numV_pos⟩ = 0 := by
      have h0 := hle ⟨0, by omega⟩
      have h1 := hle ⟨1, by omega⟩
      dsimp only at h0 h1
      rw [hdot_row] at h0 h1
      have h0' : x ⟨0, G.numV_pos⟩ ≤ 0 := by
        simpa [polyRow, dotProduct, Pi.single_apply] using h0
      have h1' : -x ⟨0, G.numV_pos⟩ ≤ 0 := by
        simpa [polyRow, dotProduct, Pi.single_apply] using h1
      linarith
    have hfeasE (e : Fin G.numE) :
        (G.toNetwork.fLower e : EReal) ≤ (fx e : EReal) ∧
        (fx e : EReal) ≤ (G.toNetwork.fUpper e : EReal) := by
      have hr0 : (2 + 4 * e.1 + 0) < 2 + 4 * G.numE + 4 * G.numV := by have := e.isLt; omega
      have hr1 : (2 + 4 * e.1 + 1) < 2 + 4 * G.numE + 4 * G.numV := by have := e.isLt; omega
      have h0 := hle ⟨2 + 4 * e.1 + 0, hr0⟩
      have h1 := hle ⟨2 + 4 * e.1 + 1, hr1⟩
      dsimp only at h0 h1
      rw [hdot_row] at h0 h1
      rw [polyRow_edge_zero G F sideE sideV e hr0] at h0
      rw [polyRow_edge_one G F sideE sideV e hr1] at h1
      constructor
      · cases hfl : G.fLower e with
        | bot => simp [hfl]
        | coe q =>
          simp only [hfl] at h0
          have h0' := (polyEdgeRow_dot_iff G (-1) e q x).mp h0
          simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at h0'
          simp only [RatNetworkInput.toNetwork_fLower, hfl, castWithBotRat_coe,
            withBotToEReal_coe, EReal.coe_le_coe_iff, hfx e]
          linarith
      · cases hfu : G.fUpper e with
        | top => simp [hfu]
        | coe q =>
          simp only [hfu] at h1
          have h1' := (polyEdgeRow_dot_iff G 1 e q x).mp h1
          simp only [Int.cast_one, one_mul] at h1'
          simp only [RatNetworkInput.toNetwork_fUpper, hfu, castWithTopRat_coe,
            withTopToEReal_coe, EReal.coe_le_coe_iff, hfx e]
          linarith
    have hfeasV (v : Fin G.numV) :
        (G.toNetwork.pLower v : EReal) ≤
            ((-(G.toNetwork.incidenceMatrix *ᵥ fx) v : ℝ) : EReal) ∧
        ((-(G.toNetwork.incidenceMatrix *ᵥ fx) v : ℝ) : EReal) ≤
            (G.toNetwork.pUpper v : EReal) := by
      have hr0 : (2 + 4 * G.numE + 4 * v.1 + 0) < 2 + 4 * G.numE + 4 * G.numV := by
        have := v.isLt; omega
      have hr1 : (2 + 4 * G.numE + 4 * v.1 + 1) < 2 + 4 * G.numE + 4 * G.numV := by
        have := v.isLt; omega
      have h0 := hle ⟨2 + 4 * G.numE + 4 * v.1 + 0, hr0⟩
      have h1 := hle ⟨2 + 4 * G.numE + 4 * v.1 + 1, hr1⟩
      dsimp only at h0 h1
      rw [hdot_row] at h0 h1
      rw [polyRow_vert_zero G F sideE sideV v hr0] at h0
      rw [polyRow_vert_one G F sideE sideV v hr1] at h1
      constructor
      · cases hpl : G.pLower v with
        | bot => simp [hpl]
        | coe q =>
          simp only [hpl] at h0
          have h0' := (polyVertRow_dot_iff G (-1) v q x).mp h0
          simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at h0'
          dsimp only [fx]
          simp only [RatNetworkInput.toNetwork_pLower, hpl, castWithBotRat_coe,
            withBotToEReal_coe, EReal.coe_le_coe_iff]
          linarith
      · cases hpu : G.pUpper v with
        | top => simp [hpu]
        | coe q =>
          simp only [hpu] at h1
          have h1' := (polyVertRow_dot_iff G 1 v q x).mp h1
          simp only [Int.cast_one, one_mul] at h1'
          dsimp only [fx]
          simp only [RatNetworkInput.toNetwork_pUpper, hpu, castWithTopRat_coe,
            withTopToEReal_coe, EReal.coe_le_coe_iff]
          linarith
    have htightE (e : Fin G.numE) (he : e ∈ F.edgeSet) :
        if !(sideE e) then (fx e : EReal) = (G.toNetwork.fLower e : EReal)
        else (fx e : EReal) = (G.toNetwork.fUpper e : EReal) := by
      have hr2 : (2 + 4 * e.1 + 2) < 2 + 4 * G.numE + 4 * G.numV := by have := e.isLt; omega
      have hr3 : (2 + 4 * e.1 + 3) < 2 + 4 * G.numE + 4 * G.numV := by have := e.isLt; omega
      have h2 := hle ⟨2 + 4 * e.1 + 2, hr2⟩
      have h3 := hle ⟨2 + 4 * e.1 + 3, hr3⟩
      dsimp only at h2 h3
      rw [hdot_row] at h2 h3
      rw [polyRow_edge_two G F sideE sideV e he hr2] at h2
      rw [polyRow_edge_three G F sideE sideV e he hr3] at h3
      have hse := hsideE e he
      split_ifs with hs
      · have hs' : sideE e = false := Bool.eq_false_iff.mpr (by simpa using hs)
        simp only [hs', Bool.not_false, ↓reduceIte] at hse
        rcases WithBot.ne_bot_iff_exists.mp hse with ⟨q, hq⟩
        have hq' : G.fLower e = (q : WithBot ℚ) := hq.symm
        simp only [hs', Bool.not_false, hq', ↓reduceIte] at h2 h3
        have h2' := (polyEdgeRow_dot_iff G 1 e q x).mp h2
        have h3' := (polyEdgeRow_dot_iff G (-1) e q x).mp h3
        simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at h2' h3'
        simp only [RatNetworkInput.toNetwork_fLower, hq', castWithBotRat_coe,
          withBotToEReal_coe, EReal.coe_eq_coe_iff, hfx e]
        linarith
      · have hs' : sideE e = true := Bool.eq_true_of_not_eq_false (by simpa using hs)
        simp only [hs', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hse
        rcases WithTop.ne_top_iff_exists.mp hse with ⟨q, hq⟩
        have hq' : G.fUpper e = (q : WithTop ℚ) := hq.symm
        simp only [hs', Bool.not_true, Bool.false_eq_true, hq', ↓reduceIte] at h2 h3
        have h2' := (polyEdgeRow_dot_iff G 1 e q x).mp h2
        have h3' := (polyEdgeRow_dot_iff G (-1) e q x).mp h3
        simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at h2' h3'
        simp only [RatNetworkInput.toNetwork_fUpper, hq', castWithTopRat_coe,
          withTopToEReal_coe, EReal.coe_eq_coe_iff, hfx e]
        linarith
    have htightV (v : Fin G.numV) (hv : v ∈ F.vertexSet) :
        if !(sideV v) then ((-(G.toNetwork.incidenceMatrix *ᵥ fx) v : ℝ) : EReal) =
            (G.toNetwork.pLower v : EReal)
        else ((-(G.toNetwork.incidenceMatrix *ᵥ fx) v : ℝ) : EReal) =
            (G.toNetwork.pUpper v : EReal) := by
      have hr2 : (2 + 4 * G.numE + 4 * v.1 + 2) < 2 + 4 * G.numE + 4 * G.numV := by
        have := v.isLt; omega
      have hr3 : (2 + 4 * G.numE + 4 * v.1 + 3) < 2 + 4 * G.numE + 4 * G.numV := by
        have := v.isLt; omega
      have h2 := hle ⟨2 + 4 * G.numE + 4 * v.1 + 2, hr2⟩
      have h3 := hle ⟨2 + 4 * G.numE + 4 * v.1 + 3, hr3⟩
      dsimp only at h2 h3
      rw [hdot_row] at h2 h3
      rw [polyRow_vert_two G F sideE sideV v hv hr2] at h2
      rw [polyRow_vert_three G F sideE sideV v hv hr3] at h3
      have hsv := hsideV v hv
      split_ifs with hs
      · have hs' : sideV v = false := Bool.eq_false_iff.mpr (by simpa using hs)
        simp only [hs', Bool.not_false, ↓reduceIte] at hsv
        rcases WithBot.ne_bot_iff_exists.mp hsv with ⟨q, hq⟩
        have hq' : G.pLower v = (q : WithBot ℚ) := hq.symm
        simp only [hs', Bool.not_false, hq', ↓reduceIte] at h2 h3
        have h2' := (polyVertRow_dot_iff G 1 v q x).mp h2
        have h3' := (polyVertRow_dot_iff G (-1) v q x).mp h3
        simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at h2' h3'
        dsimp only [fx]
        simp only [RatNetworkInput.toNetwork_pLower, hq', castWithBotRat_coe,
          withBotToEReal_coe, EReal.coe_eq_coe_iff]
        linarith
      · have hs' : sideV v = true := Bool.eq_true_of_not_eq_false (by simpa using hs)
        simp only [hs', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hsv
        rcases WithTop.ne_top_iff_exists.mp hsv with ⟨q, hq⟩
        have hq' : G.pUpper v = (q : WithTop ℚ) := hq.symm
        simp only [hs', Bool.not_true, Bool.false_eq_true, hq', ↓reduceIte] at h2 h3
        have h2' := (polyVertRow_dot_iff G 1 v q x).mp h2
        have h3' := (polyVertRow_dot_iff G (-1) v q x).mp h3
        simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at h2' h3'
        dsimp only [fx]
        simp only [RatNetworkInput.toNetwork_pUpper, hq', castWithTopRat_coe,
          withTopToEReal_coe, EReal.coe_eq_coe_iff]
        linarith
    refine ⟨hx0, (Network.mem_diffFlowPolytope_iff G.toNetwork fx).mpr ⟨⟨x, rfl⟩,
      fun v ↦ ⟨(hfeasV v).1, (hfeasV v).2⟩, fun e ↦ ⟨(hfeasE e).1, (hfeasE e).2⟩⟩,
      htightE, htightV⟩
  · rintro ⟨hx0, hmem, hte, htv⟩ r
    dsimp only
    rw [hdot_row]
    rcases (Network.mem_diffFlowPolytope_iff G.toNetwork fx).mp hmem with ⟨_, ⟨hv_feas, he_feas⟩⟩
    by_cases hr0 : r.1 = 0
    · have hrow : polyRow G F sideE sideV r = (Pi.single ⟨0, G.numV_pos⟩ 1, 0) := by
        dsimp only [polyRow]; simp [hr0]
      rw [hrow]
      simp [dotProduct, Pi.single_apply, hx0]
    · by_cases hr1 : r.1 = 1
      · have hrow : polyRow G F sideE sideV r = (-Pi.single ⟨0, G.numV_pos⟩ 1, 0) := by
          dsimp only [polyRow]; simp [hr1]
        rw [hrow]
        simp [dotProduct, Pi.single_apply, hx0]
      · by_cases hrE : r.1 < 2 + 4 * G.numE
        · set e : Fin G.numE := ⟨(r.1 - 2) / 4, div4_lt (by omega) hrE⟩
          have hdiv : r.1 = 2 + 4 * e.1 + (r.1 - 2) % 4 :=
            eq_add_mul4_div_mod (a := 2) (b := r.1) (by omega)
          by_cases hk0 : (r.1 - 2) % 4 = 0
          · have hr_eq : r = ⟨2 + 4 * e.1 + 0, by have := e.isLt; omega⟩ :=
              Fin.ext (show r.1 = 2 + 4 * e.1 + 0 by omega)
            rw [hr_eq, polyRow_edge_zero]
            cases hfl : G.fLower e with
            | bot => simp [dotProduct]
            | coe q =>
              have hle' := (he_feas e).1
              simp only [RatNetworkInput.toNetwork_fLower, hfl, castWithBotRat_coe,
                withBotToEReal_coe, EReal.coe_le_coe_iff, hfx e] at hle'
              refine (polyEdgeRow_dot_iff G (-1) e q x).mpr ?_
              simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul]
              linarith
          · by_cases hk1 : (r.1 - 2) % 4 = 1
            · have hr_eq : r = ⟨2 + 4 * e.1 + 1, by have := e.isLt; omega⟩ :=
                Fin.ext (show r.1 = 2 + 4 * e.1 + 1 by omega)
              rw [hr_eq, polyRow_edge_one]
              cases hfu : G.fUpper e with
              | top => simp [dotProduct]
              | coe q =>
                have hle' := (he_feas e).2
                simp only [RatNetworkInput.toNetwork_fUpper, hfu, castWithTopRat_coe,
                  withTopToEReal_coe, EReal.coe_le_coe_iff, hfx e] at hle'
                refine (polyEdgeRow_dot_iff G 1 e q x).mpr ?_
                simp only [Int.cast_one, one_mul]
                linarith
            · by_cases heF : e ∈ F.edgeSet
              · by_cases hk2 : (r.1 - 2) % 4 = 2
                · have hr_eq : r = ⟨2 + 4 * e.1 + 2, by have := e.isLt; omega⟩ :=
                    Fin.ext (show r.1 = 2 + 4 * e.1 + 2 by omega)
                  rw [hr_eq, polyRow_edge_two G F sideE sideV e heF]
                  by_cases hs : sideE e = true
                  · have heq' := hte e heF
                    have hne := hsideE e heF
                    simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heq' hne ⊢
                    cases hfu : G.fUpper e with
                    | top => exact absurd hfu hne
                    | coe q =>
                      simp only [RatNetworkInput.toNetwork_fUpper, hfu, castWithTopRat_coe,
                        withTopToEReal_coe, EReal.coe_eq_coe_iff,
                        Network.elasticityMatrix_transpose_mulVec_apply,
                        RatNetworkInput.toNetwork_b, RatNetworkInput.toNetwork_src,
                        RatNetworkInput.toNetwork_dst] at heq'
                      exact (polyEdgeRow_dot_iff G 1 e q x).mpr (by rw [mul_assoc, heq'])
                  · have hsf : sideE e = false := Bool.eq_false_iff.mpr hs
                    have heq' := hte e heF
                    have hne := hsideE e heF
                    simp only [hsf, Bool.not_false, ↓reduceIte] at heq' hne ⊢
                    cases hfl : G.fLower e with
                    | bot => exact absurd hfl hne
                    | coe q =>
                      simp only [RatNetworkInput.toNetwork_fLower, hfl, castWithBotRat_coe,
                        withBotToEReal_coe, EReal.coe_eq_coe_iff,
                        Network.elasticityMatrix_transpose_mulVec_apply,
                        RatNetworkInput.toNetwork_b, RatNetworkInput.toNetwork_src,
                        RatNetworkInput.toNetwork_dst] at heq'
                      exact (polyEdgeRow_dot_iff G 1 e q x).mpr (by rw [mul_assoc, heq'])
                · have hk3 : (r.1 - 2) % 4 = 3 := by omega
                  have hr_eq : r = ⟨2 + 4 * e.1 + 3, by have := e.isLt; omega⟩ :=
                    Fin.ext (show r.1 = 2 + 4 * e.1 + 3 by omega)
                  rw [hr_eq, polyRow_edge_three G F sideE sideV e heF]
                  by_cases hs : sideE e = true
                  · have heq' := hte e heF
                    have hne := hsideE e heF
                    simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heq' hne ⊢
                    cases hfu : G.fUpper e with
                    | top => exact absurd hfu hne
                    | coe q =>
                      simp only [RatNetworkInput.toNetwork_fUpper, hfu, castWithTopRat_coe,
                        withTopToEReal_coe, EReal.coe_eq_coe_iff,
                        Network.elasticityMatrix_transpose_mulVec_apply,
                        RatNetworkInput.toNetwork_b, RatNetworkInput.toNetwork_src,
                        RatNetworkInput.toNetwork_dst] at heq'
                      exact (polyEdgeRow_dot_iff G (-1) e q x).mpr (by rw [mul_assoc, heq'])
                  · have hsf : sideE e = false := Bool.eq_false_iff.mpr hs
                    have heq' := hte e heF
                    have hne := hsideE e heF
                    simp only [hsf, Bool.not_false, ↓reduceIte] at heq' hne ⊢
                    cases hfl : G.fLower e with
                    | bot => exact absurd hfl hne
                    | coe q =>
                      simp only [RatNetworkInput.toNetwork_fLower, hfl, castWithBotRat_coe,
                        withBotToEReal_coe, EReal.coe_eq_coe_iff,
                        Network.elasticityMatrix_transpose_mulVec_apply,
                        RatNetworkInput.toNetwork_b, RatNetworkInput.toNetwork_src,
                        RatNetworkInput.toNetwork_dst] at heq'
                      exact (polyEdgeRow_dot_iff G (-1) e q x).mpr (by rw [mul_assoc, heq'])
              · have hk23 : (r.1 - 2) % 4 = 2 ∨ (r.1 - 2) % 4 = 3 := by omega
                have hr_eq : r = ⟨2 + 4 * e.1 + (r.1 - 2) % 4, by have := e.isLt; omega⟩ :=
                  Fin.ext hdiv
                rw [hr_eq, polyRow_edge_inactive G F sideE sideV e heF hk23]
                simp [dotProduct]
        · set v : Fin G.numV :=
            ⟨(r.1 - (2 + 4 * G.numE)) / 4, div4_lt (by omega) (by have := r.isLt; omega)⟩
          have hdiv : r.1 = (2 + 4 * G.numE) + 4 * v.1 + (r.1 - (2 + 4 * G.numE)) % 4 :=
            eq_add_mul4_div_mod (a := 2 + 4 * G.numE) (b := r.1) (by omega)
          by_cases hk0 : (r.1 - (2 + 4 * G.numE)) % 4 = 0
          · have hr_eq : r = ⟨2 + 4 * G.numE + 4 * v.1 + 0, by have := v.isLt; omega⟩ :=
              Fin.ext (show r.1 = 2 + 4 * G.numE + 4 * v.1 + 0 by omega)
            rw [hr_eq, polyRow_vert_zero]
            cases hpl : G.pLower v with
            | bot => simp [dotProduct]
            | coe q =>
              have hle' := (hv_feas v).1
              dsimp only [fx] at hle'
              simp only [RatNetworkInput.toNetwork_pLower, hpl, castWithBotRat_coe,
                withBotToEReal_coe, EReal.coe_le_coe_iff] at hle'
              refine (polyVertRow_dot_iff G (-1) v q x).mpr ?_
              simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul]
              linarith
          · by_cases hk1 : (r.1 - (2 + 4 * G.numE)) % 4 = 1
            · have hr_eq : r = ⟨2 + 4 * G.numE + 4 * v.1 + 1, by have := v.isLt; omega⟩ :=
                Fin.ext (show r.1 = 2 + 4 * G.numE + 4 * v.1 + 1 by omega)
              rw [hr_eq, polyRow_vert_one]
              cases hpu : G.pUpper v with
              | top => simp [dotProduct]
              | coe q =>
                have hle' := (hv_feas v).2
                dsimp only [fx] at hle'
                simp only [RatNetworkInput.toNetwork_pUpper, hpu, castWithTopRat_coe,
                  withTopToEReal_coe, EReal.coe_le_coe_iff] at hle'
                refine (polyVertRow_dot_iff G 1 v q x).mpr ?_
                simp only [Int.cast_one, one_mul]
                linarith
            · by_cases hvF : v ∈ F.vertexSet
              · by_cases hk2 : (r.1 - (2 + 4 * G.numE)) % 4 = 2
                · have hr_eq : r = ⟨2 + 4 * G.numE + 4 * v.1 + 2, by have := v.isLt; omega⟩ :=
                    Fin.ext (show r.1 = 2 + 4 * G.numE + 4 * v.1 + 2 by omega)
                  rw [hr_eq, polyRow_vert_two G F sideE sideV v hvF]
                  by_cases hs : sideV v = true
                  · have heq' := htv v hvF
                    simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heq' ⊢
                    cases hpu : G.pUpper v with
                    | top => simp [RatNetworkInput.toNetwork_pUpper, hpu] at heq'
                    | coe q =>
                      simp only [RatNetworkInput.toNetwork_pUpper, hpu, castWithTopRat_coe,
                        withTopToEReal_coe, EReal.coe_eq_coe_iff] at heq'
                      exact (polyVertRow_dot_iff G 1 v q x).mpr (by rw [heq'])
                  · have hsf : sideV v = false := Bool.eq_false_iff.mpr hs
                    have heq' := htv v hvF
                    simp only [hsf, Bool.not_false, ↓reduceIte] at heq' ⊢
                    cases hpl : G.pLower v with
                    | bot => simp [RatNetworkInput.toNetwork_pLower, hpl] at heq'
                    | coe q =>
                      simp only [RatNetworkInput.toNetwork_pLower, hpl, castWithBotRat_coe,
                        withBotToEReal_coe, EReal.coe_eq_coe_iff] at heq'
                      exact (polyVertRow_dot_iff G 1 v q x).mpr (by rw [heq'])
                · have hk3 : (r.1 - (2 + 4 * G.numE)) % 4 = 3 := by omega
                  have hr_eq : r = ⟨2 + 4 * G.numE + 4 * v.1 + 3, by have := v.isLt; omega⟩ :=
                    Fin.ext (show r.1 = 2 + 4 * G.numE + 4 * v.1 + 3 by omega)
                  rw [hr_eq, polyRow_vert_three G F sideE sideV v hvF]
                  by_cases hs : sideV v = true
                  · have heq' := htv v hvF
                    simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heq' ⊢
                    cases hpu : G.pUpper v with
                    | top => simp [RatNetworkInput.toNetwork_pUpper, hpu] at heq'
                    | coe q =>
                      simp only [RatNetworkInput.toNetwork_pUpper, hpu, castWithTopRat_coe,
                        withTopToEReal_coe, EReal.coe_eq_coe_iff] at heq'
                      exact (polyVertRow_dot_iff G (-1) v q x).mpr (by rw [heq'])
                  · have hsf : sideV v = false := Bool.eq_false_iff.mpr hs
                    have heq' := htv v hvF
                    simp only [hsf, Bool.not_false, ↓reduceIte] at heq' ⊢
                    cases hpl : G.pLower v with
                    | bot => simp [RatNetworkInput.toNetwork_pLower, hpl] at heq'
                    | coe q =>
                      simp only [RatNetworkInput.toNetwork_pLower, hpl, castWithBotRat_coe,
                        withBotToEReal_coe, EReal.coe_eq_coe_iff] at heq'
                      exact (polyVertRow_dot_iff G (-1) v q x).mpr (by rw [heq'])
              · have hk23 : (r.1 - (2 + 4 * G.numE)) % 4 = 2 ∨
                    (r.1 - (2 + 4 * G.numE)) % 4 = 3 := by
                  omega
                have hr_eq : r = ⟨2 + 4 * G.numE + 4 * v.1 + (r.1 - (2 + 4 * G.numE)) % 4,
                    by have := v.isLt; omega⟩ := Fin.ext hdiv
                rw [hr_eq, polyRow_vert_inactive G F sideE sideV v hvF hk23]
                simp [dotProduct]

/-- Extracts two distinct bounded rational potentials realizing tight face conformance
along an alpha-tree `F` whenever `f ∈ Q_f(G)` is non-extremal. -/
theorem nonExtremal_exists_two_rat_potentials (G : RatNetworkInput)
    (F : AlphaForest (Fin G.numV) (Fin G.numE)) (f : Fin G.numE → ℝ)
    (hf_mem : f ∈ G.toNetwork.diffFlowPolytope)
    (hconf : ConformsWith G.toNetwork F f)
    (hnot_ext : f ∉ Set.extremePoints ℝ G.toNetwork.diffFlowPolytope) :
    ∃ (sideE : Fin G.numE → Bool) (sideV : Fin G.numV → Bool) (q₁ q₂ : Fin G.numV → ℚ),
      q₁ ≠ q₂ ∧
      RatPotentialFits G F sideE sideV (fun u ↦ (q₁ u : ℝ)) ∧
      RatPotentialFits G F sideE sideV (fun u ↦ (q₂ u : ℝ)) ∧
      let K : ℕ := 2 ^ (4 * (encodeRatNetworkInput G).length)
      let B : ℕ := 4 * ((2 * G.numV).factorial * K ^ (2 * G.numV)) ^ 4
      (∀ u : Fin G.numV,
        (q₁ u).num.natAbs ≤ B ∧ (q₁ u).den ≤ B ∧
        (q₂ u).num.natAbs ≤ B ∧ (q₂ u).den ≤ B) := by
  classical
  obtain ⟨g, hg0, _, hfg_plus, hfg_minus⟩ :=
    (not_mem_extremePoints_diffFlowPolytope_iff_exists_perturbation G.toNetwork hf_mem).mp hnot_ext
  let f₁ : Fin G.numE → ℝ := f + g
  let f₂ : Fin G.numE → ℝ := f - g
  have hf₁₂_ne : f₁ ≠ f₂ := fun heq ↦ hg0 (funext fun e ↦ by
    have h := congrFun heq e
    simp only [f₁, f₂, Pi.add_apply, Pi.sub_apply] at h
    change g e = 0
    linarith)
  have hsideE_ex : ∀ e : Fin G.numE, ∃ s : Bool,
      (e ∈ F.edgeSet → if !s then (f e : EReal) = (G.toNetwork.fLower e : EReal)
        else (f e : EReal) = (G.toNetwork.fUpper e : EReal)) ∧
      (e ∈ F.edgeSet → if !s then G.fLower e ≠ ⊥ else G.fUpper e ≠ ⊤) := fun e ↦ by
    by_cases he : e ∈ F.edgeSet
    · rcases hconf.1 e he with hlo | hhi
      · exact ⟨false, fun _ ↦ hlo, fun _ hb ↦ by simp [hb] at hlo⟩
      · exact ⟨true, fun _ ↦ hhi, fun _ ht ↦ by simp [ht] at hhi⟩
    · exact ⟨false, fun h ↦ absurd h he, fun h ↦ absurd h he⟩
  choose sideE hsideE hsideE_fin using hsideE_ex
  have hsideV_ex : ∀ v : Fin G.numV, ∃ s : Bool,
      (v ∈ F.vertexSet → if !s then ((-(G.toNetwork.incidenceMatrix *ᵥ f) v : ℝ) : EReal) =
          (G.toNetwork.pLower v : EReal)
        else ((-(G.toNetwork.incidenceMatrix *ᵥ f) v : ℝ) : EReal) =
          (G.toNetwork.pUpper v : EReal)) ∧
      (v ∈ F.vertexSet → if !s then G.pLower v ≠ ⊥ else G.pUpper v ≠ ⊤) := fun v ↦ by
    by_cases hv : v ∈ F.vertexSet
    · rcases hconf.2 v hv with hlo | hhi
      · exact ⟨false, fun _ ↦ hlo, fun _ hb ↦ by simp [hb] at hlo⟩
      · exact ⟨true, fun _ ↦ hhi, fun _ ht ↦ by simp [ht] at hhi⟩
    · exact ⟨false, fun h ↦ absurd h hv, fun h ↦ absurd h hv⟩
  choose sideV hsideV hsideV_fin using hsideV_ex
  have hf_tight (f' : Fin G.numE → ℝ) (hf' : f' = f₁ ∨ f' = f₂) :
      f' ∈ G.toNetwork.diffFlowPolytope ∧
      (∀ e ∈ F.edgeSet, if !(sideE e) then (f' e : EReal) = (G.toNetwork.fLower e : EReal)
        else (f' e : EReal) = (G.toNetwork.fUpper e : EReal)) ∧
      (∀ v ∈ F.vertexSet,
        if !(sideV v) then ((-(G.toNetwork.incidenceMatrix *ᵥ f') v : ℝ) : EReal) =
            (G.toNetwork.pLower v : EReal)
          else ((-(G.toNetwork.incidenceMatrix *ᵥ f') v : ℝ) : EReal) =
            (G.toNetwork.pUpper v : EReal)) := by
    have hmem' : f' ∈ G.toNetwork.diffFlowPolytope := by rcases hf' with rfl | rfl <;> assumption
    refine ⟨hmem', fun e he ↦ ?_, fun v hv ↦ ?_⟩
    · have hge : g e = 0 := perturbation_eq_zero_on_activeEdgeSet G.toNetwork hfg_plus hfg_minus
        ((mem_activeEdgeSet_iff G.toNetwork f e).mpr (hconf.1 e he))
      have hfeq : f' e = f e := by rcases hf' with rfl | rfl <;> simp [f₁, f₂, hge]
      rw [hfeq]; exact hsideE e he
    · have hgv : (G.toNetwork.incidenceMatrix *ᵥ g) v = 0 :=
        perturbation_nodal_eq_zero_on_activeVertexSet G.toNetwork hfg_plus hfg_minus
          ((mem_activeVertexSet_iff G.toNetwork f v).mpr (hconf.2 v hv))
      have hveq : -(G.toNetwork.incidenceMatrix *ᵥ f') v =
          -(G.toNetwork.incidenceMatrix *ᵥ f) v := by
        rcases hf' with rfl | rfl <;> simp [f₁, f₂, Matrix.mulVec_add, Matrix.mulVec_sub, hgv]
      rw [hveq]; exact hsideV v hv
  obtain ⟨⟨φ₁, hφ₁⟩, _⟩ := (Network.mem_diffFlowPolytope_iff G.toNetwork f₁).mp hfg_plus
  obtain ⟨⟨φ₂, hφ₂⟩, _⟩ := (Network.mem_diffFlowPolytope_iff G.toNetwork f₂).mp hfg_minus
  let x₁ : Fin G.numV → ℝ := fun u ↦ φ₁ u - φ₁ ⟨0, G.numV_pos⟩
  let x₂ : Fin G.numV → ℝ := fun u ↦ φ₂ u - φ₂ ⟨0, G.numV_pos⟩
  have hx₁_ind : G.toNetwork.elasticityMatrixᵀ *ᵥ x₁ = f₁ := by
    ext e; simp [x₁, Network.elasticityMatrix_transpose_mulVec_apply, ← hφ₁]
  have hx₂_ind : G.toNetwork.elasticityMatrixᵀ *ᵥ x₂ = f₂ := by
    ext e; simp [x₂, Network.elasticityMatrix_transpose_mulVec_apply, ← hφ₂]
  have hx_ne : x₁ ≠ x₂ := fun heq ↦ hf₁₂_ne (by rw [← hx₁_ind, ← hx₂_ind, heq])
  let K : ℕ := 2 ^ (4 * (encodeRatNetworkInput G).length)
  have hK : 1 ≤ K := Nat.one_le_pow _ 2 (by decide)
  let A_poly : Matrix (Fin (2 + 4 * G.numE + 4 * G.numV)) (Fin G.numV) ℤ :=
    Matrix.of fun r j ↦ (polyRow G F sideE sideV r).1 j
  let b_poly : Fin (2 + 4 * G.numE + 4 * G.numV) → ℤ :=
    fun r ↦ (polyRow G F sideE sideV r).2
  have hA_bd : ∀ r j, (A_poly r j).natAbs ≤ K := fun r j ↦
    (polyRow_bd G F sideE sideV r).1 j
  have hb_bd : ∀ r, (b_poly r).natAbs ≤ K := fun r ↦
    (polyRow_bd G F sideE sideV r).2
  have hfx₁ : f₁ = G.toNetwork.elasticityMatrixᵀ *ᵥ x₁ := hx₁_ind.symm
  have hfx₂ : f₂ = G.toNetwork.elasticityMatrixᵀ *ᵥ x₂ := hx₂_ind.symm
  have hx₁_feas : A_poly.map (Int.cast : ℤ → ℝ) *ᵥ x₁ ≤ fun r ↦ (b_poly r : ℝ) := by
    rw [poly_feas_iff G F sideE sideV hsideE_fin hsideV_fin]
    have ht := hf_tight f₁ (Or.inl rfl)
    rw [hfx₁] at ht
    exact ⟨by simp [x₁], ht.1, ht.2.1, ht.2.2⟩
  have hx₂_feas : A_poly.map (Int.cast : ℤ → ℝ) *ᵥ x₂ ≤ fun r ↦ (b_poly r : ℝ) := by
    rw [poly_feas_iff G F sideE sideV hsideE_fin hsideV_fin]
    have ht := hf_tight f₂ (Or.inr rfl)
    rw [hfx₂] at ht
    exact ⟨by simp [x₂], ht.1, ht.2.1, ht.2.2⟩
  obtain ⟨q₁, q₂, hq_ne, hq₁_le, hq₂_le, hq_bd⟩ :=
    exists_two_distinct_rat_of_intPolyhedron A_poly b_poly K hK hA_bd hb_bd hx_ne hx₁_feas hx₂_feas
  have hq_fits (q : Fin G.numV → ℚ)
      (hq : A_poly.map (Int.cast : ℤ → ℚ) *ᵥ q ≤ fun r ↦ (b_poly r : ℚ)) :
      RatPotentialFits G F sideE sideV (fun u ↦ (q u : ℝ)) := by
    rw [← poly_feas_iff G F sideE sideV hsideE_fin hsideV_fin]
    intro r
    have hle := Rat.cast_le (K := ℝ).mpr (hq r)
    dsimp only [A_poly, b_poly, Matrix.mulVec, dotProduct] at hle ⊢
    simpa only [Matrix.map_apply, Matrix.of_apply, Rat.cast_sum, Rat.cast_mul,
      Rat.cast_intCast] using hle
  refine ⟨sideE, sideV, q₁, q₂, hq_ne, hq_fits q₁ hq₁_le, hq_fits q₂ hq₂_le, fun u ↦ ?_⟩
  have hu := hq_bd u
  exact ⟨hu.1, hu.2.1.trans (Nat.le_mul_of_pos_left _ (by decide)),
    hu.2.2.1, hu.2.2.2.trans (Nat.le_mul_of_pos_left _ (by decide))⟩

end PolyhedronWitness

end Papers.arxiv_2308_07396
