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

public import Papers.arxiv_2308_07396.HardnessVerifier

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Soundness and Alpha-Tree BFS Bridge for the Degenerate Alpha-Tree Verifier

Establishes the exact arithmetic interpretation of `gDEBits`, `gDVBits`, `gDTotalBits`,
`gQScaledBits`, `gFScaledBits`, and `gBalScaledBits`, the BFS-distance characterization of
`IsAlphaTree`, and soundness (`alphaTreeNonExtremalVerifier_sound`) of
`alphaTreeNonExtremalVerifier` for `degenerateAlphaTreeLanguage`.

## Main declarations

- `Papers.arxiv_2308_07396.qRatOfW`, `Papers.arxiv_2308_07396.gDENat`,
  `Papers.arxiv_2308_07396.gDVNat`: decoded rational potentials and integer denominator
  products.
- `Papers.arxiv_2308_07396.isAlphaTree_of_dist`,
  `Papers.arxiv_2308_07396.exists_dist_of_isAlphaTree`: spanning-tree BFS distance equivalence
  for `IsAlphaTree`.
- `Papers.arxiv_2308_07396.alphaTreeNonExtremalVerifier_sound`: verifier acceptance yields
  membership in `degenerateAlphaTreeLanguage`.

## Source correspondence

Supports the $\mathrm{NP}$-membership proof of `thm:rep_prop_hard` in Section 4.2 of
`Paper-Flows.tex`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_07396

open Computability Matrix

/-! ### 1. Exact Arithmetic Bridge for Verifier Tokens and Bounds -/

section ArithmeticBridge

private lemma prod_range_erase_mul (g : ℕ → ℕ) (n u : ℕ) (hu : u < n) :
    (∏ w' ∈ Finset.range n, if decide (w' = u) then 1 else g w') * g u =
      ∏ w' ∈ Finset.range n, g w' := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    by_cases hnu : n = u
    · subst hnu
      have h1 : (∏ w' ∈ Finset.range n, if decide (w' = n) then 1 else g w') =
          ∏ w' ∈ Finset.range n, g w' :=
        Finset.prod_congr rfl fun w' hw' ↦ by
          have := Finset.mem_range.mp hw'; simp [show w' ≠ n by omega]
      have hite : (if decide (n = n) then 1 else g n) = 1 := by simp
      rw [hite, mul_one, h1]
    · simp only [decide_eq_false hnu, Bool.false_eq_true, ↓reduceIte]
      calc ((∏ w' ∈ Finset.range n, if decide (w' = u) then 1 else g w') * g n) * g u
          = ((∏ w' ∈ Finset.range n, if decide (w' = u) then 1 else g w') * g u) * g n := by
              ring
        _ = (∏ w' ∈ Finset.range n, g w') * g n := by rw [ih (by omega)]

private lemma sum_range_ite_eq_nat (f : ℕ → ℕ) (n a : ℕ) (ha : a < n) :
    ∑ u ∈ Finset.range n, (if u = a then f u else 0) = f a := by
  rw [Finset.sum_ite_eq']
  simp [Finset.mem_range.mpr ha]

lemma sum_range_eq_fin_int {n : ℕ} (f : Fin n → ℤ) :
    (∑ i ∈ Finset.range n, if h : i < n then f ⟨i, h⟩ else 0) = ∑ i : Fin n, f i := by
  have h0 : (∑ i : Fin n, f i) =
      ∑ i : Fin n, if h : i.1 < n then f ⟨i.1, h⟩ else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
  rw [h0, Fin.sum_univ_eq_sum_range (fun i ↦ if h : i < n then f ⟨i, h⟩ else 0) n]

lemma prod_range_eq_fin_nat_congr {n : ℕ} (f : Fin n → ℕ) (g : ℕ → ℕ)
    (hfg : ∀ i (hi : i < n), g i = f ⟨i, hi⟩) :
    (∏ i ∈ Finset.range n, g i) = ∏ i : Fin n, f i := by
  have h1 : (∏ i ∈ Finset.range n, g i) =
      ∏ i ∈ Finset.range n, if h : i < n then f ⟨i, h⟩ else 1 :=
    Finset.prod_congr rfl fun i hi ↦ by
      have hlt := Finset.mem_range.mp hi
      simp [hlt, hfg i hlt]
  have h0 : (∏ i : Fin n, f i) =
      ∏ i : Fin n, if h : i.1 < n then f ⟨i.1, h⟩ else 1 :=
    Finset.prod_congr rfl fun i _ ↦ by simp [i.isLt]
  rw [h1, h0, Fin.prod_univ_eq_prod_range (fun i ↦ if h : i < n then f ⟨i, h⟩ else 1) n]

lemma rat_of_ratTokens (q : ℚ) :
    ((if (if q < 0 then 1 else 0 : ℕ) = 1 then -(q.num.natAbs : ℤ)
      else (q.num.natAbs : ℤ) : ℤ) : ℚ) / (q.den : ℚ) = q := by
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
  have hnum_neg : q < 0 ↔ q.num < 0 := by
    have hq : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
    have hdp : (0 : ℚ) < q.den := Nat.cast_pos.mpr q.den_pos
    have hm : (q.num : ℚ) = q * (q.den : ℚ) := by
      field_simp [hdp.ne'] at hq; rw [mul_comm] at hq; exact hq
    constructor
    · intro hlt; exact_mod_cast (hm ▸ mul_neg_of_neg_of_pos hlt hdp : (q.num : ℚ) < 0)
    · intro hn; rw [← hq]; exact div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hn) hdp
  conv_rhs => rw [← Rat.num_div_den q]
  by_cases hneg : q < 0
  · have hle : q.num ≤ 0 := (hnum_neg.mp hneg).le
    simp [hneg, Int.ofNat_natAbs_of_nonpos hle]
  · have hge : 0 ≤ q.num := by
      by_contra hlt; push Not at hlt; exact hneg (hnum_neg.mpr hlt)
    simp [hneg, Int.natAbs_of_nonneg hge]

lemma rat_b_eq_nat_div (G : RatNetworkInput) (e : Fin G.numE) :
    ((G.b e).num.natAbs : ℚ) / ((G.b e).den : ℚ) = G.b e := by
  have h := rat_of_ratTokens (G.b e)
  have hpos : ¬ G.b e < 0 := not_lt.mpr (G.hb e).le
  simpa [hpos] using h

/-- Rational potential at vertex `u` decoded from witness `w` (`false` = `q₁`, `true` = `q₂`). -/
def qRatOfW (G : RatNetworkInput) (w : List Bool) (which : Bool) (u : Fin G.numV) : ℚ :=
  let off := potBase G.numV G.numE which
  let sgn := eqBits (wTokBits w (off + 3 * u.1)) [true]
  let num : ℤ := evalBits (wTokBits w (off + 3 * u.1 + 1))
  let den : ℤ := evalBits (wTokBits w (off + 3 * u.1 + 2))
  ((if sgn then -num else num : ℤ) : ℚ) / (den : ℚ)

/-- Product of all edge elasticity denominators `∏ e, (G.b e).den`. -/
def gDENat (G : RatNetworkInput) : ℕ :=
  ∏ e : Fin G.numE, (G.b e).den

/-- Product of all potential denominators `∏ u, den_u` in witness `w`. -/
def gDVNat (G : RatNetworkInput) (w : List Bool) (which : Bool) : ℕ :=
  ∏ u : Fin G.numV, evalBits (wTokBits w (potBase G.numV G.numE which + 3 * u.1 + 2))

lemma qRatOfW_def (G : RatNetworkInput) (w : List Bool) (which : Bool) (u : Fin G.numV) :
    qRatOfW G w which u =
      ((if eqBits (wTokBits w (potBase G.numV G.numE which + 3 * u.1)) [true] then
          -(evalBits (wTokBits w (potBase G.numV G.numE which + 3 * u.1 + 1)) : ℤ)
        else (evalBits (wTokBits w (potBase G.numV G.numE which + 3 * u.1 + 1)) : ℤ) : ℤ) : ℚ) /
        ((evalBits (wTokBits w (potBase G.numV G.numE which + 3 * u.1 + 2)) : ℤ) : ℚ) := rfl

lemma gDENat_def (G : RatNetworkInput) :
    gDENat G = ∏ e : Fin G.numE, (G.b e).den := rfl

lemma gDVNat_def (G : RatNetworkInput) (w : List Bool) (which : Bool) :
    gDVNat G w which =
      ∏ u : Fin G.numV, evalBits (wTokBits w (potBase G.numV G.numE which + 3 * u.1 + 2)) := rfl

lemma gDENat_pos (G : RatNetworkInput) : 1 ≤ gDENat G :=
  Finset.prod_pos fun e _ ↦ (G.b e).den_pos

lemma evalBits_gDEBits (G : RatNetworkInput) : evalBits (gDEBits G) = gDENat G := by
  rw [gDEBits_def, evalBits_prodBitsRec, gDENat]
  refine prod_range_eq_fin_nat_congr _ _ fun e hlt ↦ ?_
  rw [evalBits_gTokBits, ratNetworkTokens_get_edge_slice G ⟨e, hlt⟩ 4 (by omega)]
  simp [edgeTokens_def, ratTokens_def]

lemma evalBits_gDVBits (G : RatNetworkInput) (w : List Bool) (which : Bool) :
    evalBits (gDVBits G w which) = gDVNat G w which := by
  rw [gDVBits_def, evalBits_prodBitsRec, gDVNat]
  exact prod_range_eq_fin_nat_congr _ _ fun u hlt ↦ rfl

lemma evalBits_gDTotalBits (G : RatNetworkInput) (w : List Bool) (which : Bool) :
    evalBits (gDTotalBits G w which) = gDENat G * gDVNat G w which := by
  rw [gDTotalBits_def, evalBits_mulBits, evalBits_gDEBits, evalBits_gDVBits]

lemma evalSigned_gQScaledBits (G : RatNetworkInput) (w : List Bool) (which : Bool)
    (u : Fin G.numV)
    (hden : 1 ≤ evalBits (wTokBits w (potBase G.numV G.numE which + 3 * u.1 + 2))) :
    (evalSigned (gQScaledBits G w which u.1) : ℚ) =
      (gDVNat G w which : ℚ) * qRatOfW G w which u := by
  let off := potBase G.numV G.numE which
  let g (w' : ℕ) : ℕ := evalBits (wTokBits w (off + 3 * w' + 2))
  let denOther := ∏ w' ∈ Finset.range G.numV, if decide (w' = u.1) then 1 else g w'
  have hprod : denOther * g u.1 = gDVNat G w which := by
    have h1 : (∏ w' ∈ Finset.range G.numV, g w') = gDVNat G w which :=
      prod_range_eq_fin_nat_congr _ _ fun w' _ ↦ rfl
    rw [← h1]
    exact prod_range_erase_mul g G.numV u.1 u.isLt
  have hEvalOther :
      evalBits (prodBitsRec (fun w' ↦ if decide (w' = u.1) then [true] else
        wTokBits w (off + 3 * w' + 2)) G.numV) = denOther := by
    rw [evalBits_prodBitsRec]
    refine Finset.prod_congr rfl fun w' _ ↦ ?_
    by_cases hw' : decide (w' = u.1) = true <;> simp [hw', g]
  have hg_ne0 : g u.1 ≠ 0 := by dsimp [g, off]; exact Nat.ne_of_gt hden
  have hgPos : (g u.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_ne0
  have hq : (gDVNat G w which : ℚ) / (g u.1 : ℚ) = (denOther : ℚ) := by
    have : (denOther : ℚ) * (g u.1 : ℚ) = (gDVNat G w which : ℚ) := by exact_mod_cast hprod
    field_simp [hgPos]; linarith
  rw [gQScaledBits_def, evalSigned_sFromBit, evalBits_mulBits, hEvalOther]
  dsimp only [qRatOfW, off]
  by_cases hs : eqBits (wTokBits w (potBase G.numV G.numE which + 3 * u.1)) [true] = true
  · simp only [hs, ↓reduceIte, Int.cast_neg, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    rw [← hq]
    ring
  · have hsf : eqBits (wTokBits w (potBase G.numV G.numE which + 3 * u.1)) [true] = false :=
      Bool.eq_false_iff.mpr hs
    rw [hsf]
    simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    rw [← hq]
    ring

lemma evalSigned_gFScaledBits (G : RatNetworkInput) (w : List Bool) (which : Bool)
    (e : Fin G.numE)
    (hden : ∀ u : Fin G.numV,
      1 ≤ evalBits (wTokBits w (potBase G.numV G.numE which + 3 * u.1 + 2))) :
    (evalSigned (gFScaledBits G w which e.1) : ℚ) =
      ((gDENat G * gDVNat G w which : ℕ) : ℚ) *
        (G.b e * (qRatOfW G w which (G.dst e) - qRatOfW G w which (G.src e))) := by
  let gE (e' : ℕ) : ℕ := evalBits (gTokBits G (2 + 13 * e' + 4))
  let bOther := ∏ e' ∈ Finset.range G.numE, if decide (e' = e.1) then 1 else gE e'
  have hgEe : ∀ e' : Fin G.numE, gE e'.1 = (G.b e').den := fun e' ↦ by
    dsimp only [gE]
    rw [evalBits_gTokBits, ratNetworkTokens_get_edge_slice G e' 4 (by omega)]
    simp [edgeTokens_def, ratTokens_def]
  have hbOther_prod : bOther * (G.b e).den = gDENat G := by
    have h1 : bOther * gE e.1 = ∏ e' ∈ Finset.range G.numE, gE e' :=
      prod_range_erase_mul gE G.numE e.1 e.isLt
    have h2 : (∏ e' ∈ Finset.range G.numE, gE e') = gDENat G :=
      prod_range_eq_fin_nat_congr _ _ fun e' hlt ↦ hgEe ⟨e', hlt⟩
    rw [← hgEe e, h1, h2]
  have hbNum : evalBits (gTokBits G (2 + 13 * e.1 + 3)) = (G.b e).num.natAbs := by
    rw [evalBits_gTokBits, ratNetworkTokens_get_edge_slice G e 3 (by omega)]
    simp [edgeTokens_def, ratTokens_def]
  have hLookup (delta : ℕ) (v : Fin G.numV)
      (hv : evalBits (gTokBits G (2 + 13 * e.1 + delta)) = v.1) :
      evalSigned
        (sumBitsRec (fun u ↦ if eqBits (gTokBits G (2 + 13 * e.1 + delta)) (encodeBinaryNat u)
            then (gQScaledBits G w which u).1 else []) G.numV,
         sumBitsRec (fun u ↦ if eqBits (gTokBits G (2 + 13 * e.1 + delta)) (encodeBinaryNat u)
            then (gQScaledBits G w which u).2 else []) G.numV) =
        evalSigned (gQScaledBits G w which v.1) := by
    simp only [evalSigned_def, evalBits_sumBitsRec]
    have h1 : (∑ u ∈ Finset.range G.numV, evalBits (if eqBits (gTokBits G (2 + 13 * e.1 + delta))
          (encodeBinaryNat u) then (gQScaledBits G w which u).1 else [])) =
        evalBits (gQScaledBits G w which v.1).1 := by
      have hcongr : ∀ u ∈ Finset.range G.numV,
          evalBits (if eqBits (gTokBits G (2 + 13 * e.1 + delta)) (encodeBinaryNat u)
            then (gQScaledBits G w which u).1 else []) =
          (if u = v.1 then evalBits (gQScaledBits G w which u).1 else 0) := fun u _ ↦ by
        rw [eqBits_eq_decide, hv, evalBits_encodeBinaryNat]
        by_cases huv : u = v.1
        · subst huv; simp
        · simp [huv, Ne.symm huv]
      rw [Finset.sum_congr rfl hcongr, sum_range_ite_eq_nat _ G.numV v.1 v.isLt]
    have h2 : (∑ u ∈ Finset.range G.numV, evalBits (if eqBits (gTokBits G (2 + 13 * e.1 + delta))
          (encodeBinaryNat u) then (gQScaledBits G w which u).2 else [])) =
        evalBits (gQScaledBits G w which v.1).2 := by
      have hcongr : ∀ u ∈ Finset.range G.numV,
          evalBits (if eqBits (gTokBits G (2 + 13 * e.1 + delta)) (encodeBinaryNat u)
            then (gQScaledBits G w which u).2 else []) =
          (if u = v.1 then evalBits (gQScaledBits G w which u).2 else 0) := fun u _ ↦ by
        rw [eqBits_eq_decide, hv, evalBits_encodeBinaryNat]
        by_cases huv : u = v.1
        · subst huv; simp
        · simp [huv, Ne.symm huv]
      rw [Finset.sum_congr rfl hcongr, sum_range_ite_eq_nat _ G.numV v.1 v.isLt]
    rw [h1, h2]
  have hSrcV : evalBits (gTokBits G (2 + 13 * e.1 + 0)) = (G.src e).1 := by
    rw [evalBits_gTokBits, ratNetworkTokens_get_edge_slice G e 0 (by omega)]
    simp [edgeTokens_def]
  have hDstV : evalBits (gTokBits G (2 + 13 * e.1 + 1)) = (G.dst e).1 := by
    rw [evalBits_gTokBits, ratNetworkTokens_get_edge_slice G e 1 (by omega)]
    simp [edgeTokens_def]
  have hEvalOther :
      evalBits (prodBitsRec (fun e' ↦ if decide (e' = e.1) then [true] else
        gTokBits G (2 + 13 * e' + 4)) G.numE) = bOther := by
    rw [evalBits_prodBitsRec]
    refine Finset.prod_congr rfl fun e' _ ↦ ?_
    by_cases he' : decide (e' = e.1) = true <;> simp [he', gE]
  rw [gFScaledBits_def, evalSigned_sMul, evalSigned_sSub]
  have hQSrc := hLookup 0 (G.src e) hSrcV
  have hQDst := hLookup 1 (G.dst e) hDstV
  simp only [add_zero] at hQSrc
  rw [hQSrc, hQDst]
  have hBS : evalSigned (mulBits (gTokBits G (2 + 13 * e.1 + 3)) (prodBitsRec (fun e' ↦
      if decide (e' = e.1) then [true] else gTokBits G (2 + 13 * e' + 4)) G.numE), []) =
      (((G.b e).num.natAbs * bOther : ℕ) : ℤ) := by
    simp only [evalSigned_def, evalBits_mulBits, hbNum, hEvalOther, evalBits_nil, Nat.cast_zero,
      sub_zero]
  rw [hBS]
  have hbden : ((G.b e).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (G.b e).den_pos.ne'
  have hbO_q : (bOther : ℚ) = (gDENat G : ℚ) / ((G.b e).den : ℚ) := by
    have : (bOther : ℚ) * ((G.b e).den : ℚ) = (gDENat G : ℚ) := by exact_mod_cast hbOther_prod
    field_simp [hbden]; linarith
  have hb_eq : G.b e = ((G.b e).num.natAbs : ℚ) / ((G.b e).den : ℚ) :=
    (rat_b_eq_nat_div G e).symm
  conv_rhs => rw [hb_eq]
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, Nat.cast_mul]
  rw [evalSigned_gQScaledBits G w which (G.dst e) (hden _),
    evalSigned_gQScaledBits G w which (G.src e) (hden _), hbO_q]
  ring

lemma evalSigned_gBalScaledBits (G : RatNetworkInput) (w : List Bool) (which : Bool)
    (v : Fin G.numV)
    (hden : ∀ u : Fin G.numV,
      1 ≤ evalBits (wTokBits w (potBase G.numV G.numE which + 3 * u.1 + 2))) :
    (evalSigned (gBalScaledBits G w which v.1) : ℝ) =
      ((gDENat G * gDVNat G w which : ℕ) : ℝ) *
        (-(G.toNetwork.incidenceMatrix *ᵥ
          (G.toNetwork.elasticityMatrixᵀ *ᵥ fun u ↦ (qRatOfW G w which u : ℝ))) v) := by
  let f : Fin G.numE → ℝ :=
    G.toNetwork.elasticityMatrixᵀ *ᵥ fun u ↦ (qRatOfW G w which u : ℝ)
  have hf_eq (e : Fin G.numE) :
      (evalSigned (gFScaledBits G w which e.1) : ℝ) =
        ((gDENat G * gDVNat G w which : ℕ) : ℝ) * f e := by
    have hq := congrArg (Rat.cast : ℚ → ℝ) (evalSigned_gFScaledBits G w which e hden)
    simpa [f, Network.elasticityMatrix_transpose_mulVec_apply] using hq
  have hSrc (e : Fin G.numE) :
      eqBits (gTokBits G (2 + 13 * e.1)) (encodeBinaryNat v.1) = decide (G.src e = v) := by
    rw [eqBits_eq_decide, evalBits_gTokBits]
    have h0 := ratNetworkTokens_get_edge_slice G e 0 (by omega)
    simp only [add_zero] at h0
    rw [h0]
    simp [edgeTokens_def, Fin.ext_iff]
  have hDst (e : Fin G.numE) :
      eqBits (gTokBits G (2 + 13 * e.1 + 1)) (encodeBinaryNat v.1) = decide (G.dst e = v) := by
    rw [eqBits_eq_decide, evalBits_gTokBits, ratNetworkTokens_get_edge_slice G e 1 (by omega)]
    simp [edgeTokens_def, Fin.ext_iff]
  rw [gBalScaledBits_def]
  have hInt : evalSigned
      (sumBitsRec (fun e ↦
          if eqBits (gTokBits G (2 + 13 * e)) (encodeBinaryNat v.1) then
            (gFScaledBits G w which e).1
          else if eqBits (gTokBits G (2 + 13 * e + 1)) (encodeBinaryNat v.1) then
            (gFScaledBits G w which e).2
          else []) G.numE,
       sumBitsRec (fun e ↦
          if eqBits (gTokBits G (2 + 13 * e)) (encodeBinaryNat v.1) then
            (gFScaledBits G w which e).2
          else if eqBits (gTokBits G (2 + 13 * e + 1)) (encodeBinaryNat v.1) then
            (gFScaledBits G w which e).1
          else []) G.numE) =
      ∑ e : Fin G.numE,
        if G.src e = v then evalSigned (gFScaledBits G w which e.1)
        else if G.dst e = v then -evalSigned (gFScaledBits G w which e.1)
        else 0 := by
    simp only [evalSigned_def, evalBits_sumBitsRec, Nat.cast_sum, ← Finset.sum_sub_distrib]
    rw [← sum_range_eq_fin_int]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hlt := Finset.mem_range.mp he
    simp only [hlt, ↓reduceDIte]
    rw [hSrc ⟨e, hlt⟩, hDst ⟨e, hlt⟩]
    by_cases hs : G.src ⟨e, hlt⟩ = v
    · simp [hs]
    · by_cases hd : G.dst ⟨e, hlt⟩ = v
      · simp only [hs, hd, ↓reduceIte, decide_false, decide_true, Bool.false_eq_true]
        ring
      · simp [hs, hd]
  have hnet := G.toNetwork.neg_incidenceMatrix_mulVec_apply f v
  change _ = ((gDENat G * gDVNat G w which : ℕ) : ℝ) * (-(G.toNetwork.incidenceMatrix *ᵥ f)) v
  rw [hInt, hnet]
  simp only [Int.cast_sum, Int.cast_ite, Int.cast_neg, Int.cast_zero, hf_eq]
  have hSplit :
      (∑ e : Fin G.numE,
          if G.src e = v then ((gDENat G * gDVNat G w which : ℕ) : ℝ) * f e
          else if G.dst e = v then -(((gDENat G * gDVNat G w which : ℕ) : ℝ) * f e)
          else 0) =
        ((gDENat G * gDVNat G w which : ℕ) : ℝ) *
          ((∑ e : Fin G.numE, if G.src e = v then f e else 0) -
           (∑ e : Fin G.numE, if G.dst e = v then f e else 0)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hs : G.src e = v
    · have hnd : G.dst e ≠ v := fun hd ↦ G.noLoop e (hs.trans hd.symm)
      simp [hs, hnd]
    · by_cases hd : G.dst e = v <;> simp [hs, hd]
  rw [hSplit, Network.deltaOut_def, Network.deltaIn_def, Finset.sum_filter, Finset.sum_filter]
  rfl

lemma withBotRat_tokens_bridge (val : SignedBits) (dTotal : ℕ) (hd : 1 ≤ dTotal)
    (x : WithBot ℚ) :
    let t := withBotRatTokens x
    (checkLowerBoundBits val (encodeBinaryNat dTotal) (encodeBinaryNat (t.getD 0 0))
      (encodeBinaryNat (t.getD 1 0)) (encodeBinaryNat (t.getD 2 0))
      (encodeBinaryNat (t.getD 3 0)) = true ↔
      (castWithBotRat x : EReal) ≤ (((evalSigned val : ℝ) / (dTotal : ℝ) : ℝ) : EReal)) ∧
    (checkTightBoundBits val (encodeBinaryNat dTotal) (encodeBinaryNat (t.getD 0 0))
      (encodeBinaryNat (t.getD 1 0)) (encodeBinaryNat (t.getD 2 0))
      (encodeBinaryNat (t.getD 3 0)) = true ↔
      (((evalSigned val : ℝ) / (dTotal : ℝ) : ℝ) : EReal) = (castWithBotRat x : EReal)) := by
  have hd_pos : (0 : ℝ) < (dTotal : ℝ) := Nat.cast_pos.mpr (by omega)
  cases x with
  | bot =>
    simp [checkLowerBoundBits_def, checkTightBoundBits_def, eqBits_eq_decide]
  | coe q =>
    have hq_den_pos : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.den_pos
    have hq_val : ((if (if q < 0 then 1 else 0 : ℕ) = 1 then -(q.num.natAbs : ℤ)
        else (q.num.natAbs : ℤ) : ℤ) : ℝ) / (q.den : ℝ) = (q : ℝ) := by
      simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using
        congrArg (Rat.cast : ℚ → ℝ) (rat_of_ratTokens q)
    simp only [withBotRatTokens_coe, ratTokens_def, checkLowerBoundBits_def,
      checkTightBoundBits_def, List.getD_cons_zero, List.getD_cons_succ, eqBits_eq_decide,
      evalBits_encodeBinaryNat, evalBits_cons, Bool.toNat_true, evalBits_nil, mul_zero, add_zero,
      decide_true, Bool.not_true, Bool.false_or, Bool.true_and,
      sLe_eq_decide, sEq_eq_decide, evalSigned_sMul, evalSigned_sFromBit,
      castWithBotRat_coe, withBotToEReal_coe, EReal.coe_le_coe_iff, EReal.coe_eq_coe_iff]
    simp only [evalSigned_def, evalBits_encodeBinaryNat, evalBits_nil, Nat.cast_zero, sub_zero,
      decide_eq_true_eq]
    constructor
    · rw [le_div_iff₀ hd_pos, ← hq_val, div_mul_eq_mul_div, div_le_iff₀ hq_den_pos]
      exact mod_cast Iff.rfl
    · rw [div_eq_iff hd_pos.ne', ← hq_val, div_mul_eq_mul_div, eq_div_iff hq_den_pos.ne']
      exact mod_cast Iff.rfl

lemma withTopRat_tokens_bridge (val : SignedBits) (dTotal : ℕ) (hd : 1 ≤ dTotal)
    (x : WithTop ℚ) :
    let t := withTopRatTokens x
    (checkUpperBoundBits val (encodeBinaryNat dTotal) (encodeBinaryNat (t.getD 0 0))
      (encodeBinaryNat (t.getD 1 0)) (encodeBinaryNat (t.getD 2 0))
      (encodeBinaryNat (t.getD 3 0)) = true ↔
      (((evalSigned val : ℝ) / (dTotal : ℝ) : ℝ) : EReal) ≤ (castWithTopRat x : EReal)) ∧
    (checkTightBoundBits val (encodeBinaryNat dTotal) (encodeBinaryNat (t.getD 0 0))
      (encodeBinaryNat (t.getD 1 0)) (encodeBinaryNat (t.getD 2 0))
      (encodeBinaryNat (t.getD 3 0)) = true ↔
      (((evalSigned val : ℝ) / (dTotal : ℝ) : ℝ) : EReal) = (castWithTopRat x : EReal)) := by
  have hd_pos : (0 : ℝ) < (dTotal : ℝ) := Nat.cast_pos.mpr (by omega)
  cases x with
  | top =>
    simp [checkUpperBoundBits_def, checkTightBoundBits_def, eqBits_eq_decide]
  | coe q =>
    have hq_den_pos : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.den_pos
    have hq_val : ((if (if q < 0 then 1 else 0 : ℕ) = 1 then -(q.num.natAbs : ℤ)
        else (q.num.natAbs : ℤ) : ℤ) : ℝ) / (q.den : ℝ) = (q : ℝ) := by
      simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using
        congrArg (Rat.cast : ℚ → ℝ) (rat_of_ratTokens q)
    simp only [withTopRatTokens_coe, ratTokens_def, checkUpperBoundBits_def,
      checkTightBoundBits_def, List.getD_cons_zero, List.getD_cons_succ, eqBits_eq_decide,
      evalBits_encodeBinaryNat, evalBits_cons, Bool.toNat_true, evalBits_nil, mul_zero, add_zero,
      decide_true, Bool.not_true, Bool.false_or, Bool.true_and,
      sLe_eq_decide, sEq_eq_decide, evalSigned_sMul, evalSigned_sFromBit,
      castWithTopRat_coe, withTopToEReal_coe, EReal.coe_le_coe_iff, EReal.coe_eq_coe_iff]
    simp only [evalSigned_def, evalBits_encodeBinaryNat, evalBits_nil, Nat.cast_zero, sub_zero,
      decide_eq_true_eq]
    constructor
    · rw [div_le_iff₀ hd_pos, ← hq_val, div_mul_eq_mul_div, le_div_iff₀ hq_den_pos]
      exact mod_cast Iff.rfl
    · rw [div_eq_iff hd_pos.ne', ← hq_val, div_mul_eq_mul_div, eq_div_iff hq_den_pos.ne']
      exact mod_cast Iff.rfl

lemma checkLowerBoundBits_congr_d (val : SignedBits) (d₁ d₂ bF bS bN bD : List Bool)
    (hd : evalBits d₁ = evalBits d₂) :
    checkLowerBoundBits val d₁ bF bS bN bD = checkLowerBoundBits val d₂ bF bS bN bD := by
  simp only [checkLowerBoundBits_def, sLe_eq_decide, evalSigned_sMul]
  simp only [evalSigned_def, evalBits_nil, Nat.cast_zero, sub_zero, hd]

lemma checkUpperBoundBits_congr_d (val : SignedBits) (d₁ d₂ bF bS bN bD : List Bool)
    (hd : evalBits d₁ = evalBits d₂) :
    checkUpperBoundBits val d₁ bF bS bN bD = checkUpperBoundBits val d₂ bF bS bN bD := by
  simp only [checkUpperBoundBits_def, sLe_eq_decide, evalSigned_sMul]
  simp only [evalSigned_def, evalBits_nil, Nat.cast_zero, sub_zero, hd]

lemma checkTightBoundBits_congr_d (val : SignedBits) (d₁ d₂ bF bS bN bD : List Bool)
    (hd : evalBits d₁ = evalBits d₂) :
    checkTightBoundBits val d₁ bF bS bN bD = checkTightBoundBits val d₂ bF bS bN bD := by
  simp only [checkTightBoundBits_def, sEq_eq_decide, evalSigned_sMul]
  simp only [evalSigned_def, evalBits_nil, Nat.cast_zero, sub_zero, hd]

end ArithmeticBridge

/-! ### 2. BFS Distance Certificate for Alpha-Trees -/

section AlphaTreeBFS

/-- A spanning BFS distance witness yields `IsAlphaTree`. -/
theorem isAlphaTree_of_dist (G : RatNetworkInput)
    (F : AlphaForest (Fin G.numV) (Fin G.numE))
    (α : F.vertexSet → Fin G.numE) (hinj : Function.Injective α)
    (hinc : ∀ v : F.vertexSet, α v ∉ F.edgeSet ∧ (G.src (α v) = v.1 ∨ G.dst (α v) = v.1))
    (hsize : F.size = G.numV - 1)
    (dist : Fin G.numV → ℕ) (_hdist0 : dist ⟨0, G.numV_pos⟩ = 0)
    (hstep : ∀ v : Fin G.numV, v ≠ ⟨0, G.numV_pos⟩ → 0 < dist v ∧
      ∃ e ∈ F.edgeSet ∪ Finset.univ.image α,
        (G.src e = v ∧ dist (G.dst e) + 1 = dist v) ∨
        (G.dst e = v ∧ dist (G.src e) + 1 = dist v)) :
    IsAlphaTree G.toNetwork F := by
  let S := F.edgeSet ∪ Finset.univ.image α
  have hreach0 : ∀ k : ℕ, ∀ v : Fin G.numV, dist v ≤ k →
      (edgeInducedGraph G.toNetwork S).Reachable ⟨0, G.numV_pos⟩ v := by
    intro k
    induction k with
    | zero =>
      intro v hdv
      by_cases hv : v = ⟨0, G.numV_pos⟩
      · subst hv; exact SimpleGraph.Reachable.rfl
      · exact absurd (hstep v hv).1 (by omega)
    | succ k ih =>
      intro v hdv
      by_cases hv : v = ⟨0, G.numV_pos⟩
      · subst hv; exact SimpleGraph.Reachable.rfl
      · obtain ⟨_, e, heS, ⟨hs, hd⟩ | ⟨hd, hs⟩⟩ := hstep v hv
        · have hu := ih (G.dst e) (by omega)
          have hadj : (edgeInducedGraph G.toNetwork S).Adj (G.dst e) v := by
            rw [edgeInducedGraph_adj]
            exact ⟨(hs ▸ G.noLoop e).symm, e, heS, Or.inr ⟨hs, rfl⟩⟩
          exact hu.trans hadj.reachable
        · have hu := ih (G.src e) (by omega)
          have hadj : (edgeInducedGraph G.toNetwork S).Adj (G.src e) v := by
            rw [edgeInducedGraph_adj]
            exact ⟨hd ▸ G.noLoop e, e, heS, Or.inl ⟨rfl, hd⟩⟩
          exact hu.trans hadj.reachable
  have hne : Nonempty (Fin G.numV) := G.weaklyConnected.nonempty
  have hconn : (edgeInducedGraph G.toNetwork S).Connected := ⟨fun u v ↦
    (hreach0 (dist u) u le_rfl).symm.trans (hreach0 (dist v) v le_rfl)⟩
  have hcard : Nat.card (edgeInducedGraph G.toNetwork S).edgeSet + 1 = Nat.card (Fin G.numV) := by
    change (edgeInducedGraph G.toNetwork S).edgeSet.ncard + 1 = Nat.card (Fin G.numV)
    rw [ncard_edgeSet_edgeInducedGraph, card_union_image_eq_size hinj (fun v ↦ (hinc v).1),
      hsize, Nat.card_eq_fintype_card, Fintype.card_fin]
    have := G.numV_pos; omega
  have hacyc : (edgeInducedGraph G.toNetwork S).IsAcyclic :=
    (SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hcard⟩).isAcyclic
  rw [isAlphaTree_iff_size_eq]
  exact ⟨⟨α, hinj, hinc, hacyc⟩, by simpa using hsize⟩

/-- Every alpha-tree admits an orientation map and BFS distance witness. -/
theorem exists_dist_of_isAlphaTree (G : RatNetworkInput)
    {F : AlphaForest (Fin G.numV) (Fin G.numE)} (hF : IsAlphaTree G.toNetwork F) :
    ∃ (α : F.vertexSet → Fin G.numE) (dist : Fin G.numV → ℕ),
      Function.Injective α ∧
      (∀ v : F.vertexSet, α v ∉ F.edgeSet ∧ (G.src (α v) = v.1 ∨ G.dst (α v) = v.1)) ∧
      F.size = G.numV - 1 ∧
      dist ⟨0, G.numV_pos⟩ = 0 ∧
      ∀ v : Fin G.numV, v ≠ ⟨0, G.numV_pos⟩ → 0 < dist v ∧ dist v < G.numV ∧
        ∃ e ∈ F.edgeSet ∪ Finset.univ.image α, ∃ u : Fin G.numV,
          ((G.src e = v ∧ G.dst e = u) ∨ (G.dst e = v ∧ G.src e = u)) ∧
          dist u + 1 = dist v := by
  rw [isAlphaTree_iff_size_eq] at hF
  rcases hF with ⟨⟨α, hinj, hinc, hacyc⟩, hsize⟩
  simp only [Fintype.card_fin] at hsize
  let S := F.edgeSet ∪ Finset.univ.image α
  have hS_card : S.card = G.numV - 1 :=
    (card_union_image_eq_size hinj fun v ↦ (hinc v).1).trans hsize
  have hcomp := hacyc.ncard_edgeSet_add_card_connectedComponent
  rw [ncard_edgeSet_edgeInducedGraph, hS_card,
    Nat.card_eq_fintype_card (α := Fin G.numV), Fintype.card_fin] at hcomp
  have hcc_one : Nat.card (edgeInducedGraph G.toNetwork S).ConnectedComponent = 1 := by
    dsimp only [S]
    have := G.numV_pos
    omega
  have hconn : (edgeInducedGraph G.toNetwork S).Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨0, G.numV_pos⟩, fun v ↦ ?_⟩
    rw [← SimpleGraph.ConnectedComponent.eq]
    have hsub : Subsingleton (edgeInducedGraph G.toNetwork S).ConnectedComponent :=
      Finite.card_le_one_iff_subsingleton.mp hcc_one.le
    exact Subsingleton.elim _ _
  let dist (v : Fin G.numV) : ℕ :=
    (edgeInducedGraph G.toNetwork S).dist ⟨0, G.numV_pos⟩ v
  have hfirst_step :
      ∀ (v : Fin G.numV) (p : (edgeInducedGraph G.toNetwork S).Walk v ⟨0, G.numV_pos⟩),
      v ≠ ⟨0, G.numV_pos⟩ → p.length = dist v →
      ∃ u : Fin G.numV, (edgeInducedGraph G.toNetwork S).Adj v u ∧ dist u + 1 = dist v := by
    intro v p hv hp
    cases p with
    | nil => exact absurd rfl hv
    | @cons _ u _ hadj p' =>
      have h1 : dist u ≤ p'.length := by
        simpa [dist, SimpleGraph.dist_comm] using (edgeInducedGraph G.toNetwork S).dist_le p'
      have h2 : dist v ≤ dist u + 1 := by
        have htri := hconn.dist_triangle (u := ⟨0, G.numV_pos⟩) (v := u) (w := v)
        have hduv : (edgeInducedGraph G.toNetwork S).dist u v = 1 :=
          SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm
        simpa [dist, hduv] using htri
      have hp' : p'.length + 1 = dist v := hp
      exact ⟨u, hadj, by omega⟩
  refine ⟨α, dist, hinj, hinc, hsize, SimpleGraph.dist_self, fun v hv ↦ ?_⟩
  have hpos : 0 < dist v := hconn.pos_dist_of_ne hv.symm
  obtain ⟨p, hp_path, hp_len⟩ := hconn.exists_path_of_dist v ⟨0, G.numV_pos⟩
  have hlen_eq : p.length = dist v := by rw [hp_len, SimpleGraph.dist_comm]
  have hlt_nV : dist v < G.numV := by
    have h1 : p.support.length ≤ G.numV := by
      simpa using hp_path.support_nodup.length_le_card
    have h2 : p.support.length = p.length + 1 := p.length_support
    omega
  obtain ⟨u, hadj, hdu⟩ := hfirst_step v p hv hlen_eq
  rw [edgeInducedGraph_adj] at hadj
  rcases hadj with ⟨_, e, heS, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨hpos, hlt_nV, e, heS, G.dst e, Or.inl ⟨rfl, rfl⟩, hdu⟩
  · exact ⟨hpos, hlt_nV, e, heS, G.src e, Or.inr ⟨rfl, rfl⟩, hdu⟩

end AlphaTreeBFS

/-! ### 3. Soundness of `alphaTreeNonExtremalVerifier` -/

section Soundness

/-- Verifier acceptance implies `G ∈ degenerateAlphaTreeLanguage`. -/
theorem alphaTreeNonExtremalVerifier_sound {G : RatNetworkInput} {w : List Bool}
    (hV : alphaTreeNonExtremalVerifier (G, w) = true) :
    G ∈ degenerateAlphaTreeLanguage := by
  rw [alphaTreeNonExtremalVerifier_def] at hV
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true,
    decide_eq_true_eq] at hV
  rcases hV with ⟨⟨⟨⟨⟨⟨⟨⟨hshapeE, hshapeV⟩, hnorm⟩, hdiff⟩, halpha⟩, hsize⟩,
    ⟨hdist0, hdistStep⟩⟩, hpot1⟩, hpot2⟩
  let nV := G.numV
  let nE := G.numE
  let inEFb (e : Fin nE) : Bool := eqBits (wTokBits w e.1) [true]
  let inVFb (v : Fin nV) : Bool := eqBits (wTokBits w (2 * nE + v.1)) [true]
  let F : AlphaForest (Fin nV) (Fin nE) :=
    ⟨Finset.univ.filter fun e ↦ inEFb e = true, Finset.univ.filter fun v ↦ inVFb v = true⟩
  have hden : ∀ (which : Bool) (u : Fin nV),
      1 ≤ evalBits (wTokBits w (potBase nV nE which + 3 * u.1 + 2)) := fun which u ↦ by
    have hu := hshapeV u.1 u.isLt
    simp only [cmpBits_eq_decide, evalBits_cons, Bool.toNat_true, evalBits_nil, mul_zero,
      add_zero, decide_eq_true_eq] at hu
    cases which
    · exact hu.1.1.2
    · exact hu.2
  have hα_ex : ∀ v : F.vertexSet, ∃ e : Fin nE,
      evalBits (wTokBits w (2 * nE + 2 * nV + v.1.1)) = e.1 ∧
      e ∉ F.edgeSet ∧ (G.src e = v.1 ∨ G.dst e = v.1) := by
    intro v
    have hv_mem : inVFb v.1 = true := (Finset.mem_filter.mp v.2).2
    have hv := halpha v.1.1 v.1.isLt
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true,
      List.all_eq_true, List.mem_range] at hv
    rcases hv with hno | ⟨⟨e, heLt, ⟨⟨heq, henot⟩, hend⟩⟩, _⟩
    · exact absurd hv_mem (by simpa [inVFb] using hno)
    · refine ⟨⟨e, heLt⟩, ?_, ?_, ?_⟩
      · rw [eqBits_eq_decide, evalBits_encodeBinaryNat] at heq
        exact decide_eq_true_iff.mp heq
      · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, inEFb]
        intro hmem; simp [hmem] at henot
      · rcases hend with hs | hd
        · left
          have h0 := ratNetworkTokens_get_edge_slice G ⟨e, heLt⟩ 0 (by omega)
          simp only [add_zero] at h0
          rw [eqBits_eq_decide, evalBits_gTokBits, h0, evalBits_encodeBinaryNat] at hs
          exact Fin.ext (by simpa [edgeTokens_def] using decide_eq_true_iff.mp hs)
        · right
          rw [eqBits_eq_decide, evalBits_gTokBits, ratNetworkTokens_get_edge_slice G
            ⟨e, heLt⟩ 1 (by omega), evalBits_encodeBinaryNat] at hd
          exact Fin.ext (by simpa [edgeTokens_def] using decide_eq_true_iff.mp hd)
  choose α hα_val hα_notmem hα_end using hα_ex
  have hα_inj : Function.Injective α := by
    intro v₁ v₂ heq
    by_contra hne
    have hv1 := halpha v₁.1.1 v₁.1.isLt
    have hv1_mem : inVFb v₁.1 = true := (Finset.mem_filter.mp v₁.2).2
    have hv2_mem : inVFb v₂.1 = true := (Finset.mem_filter.mp v₂.2).2
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true,
      List.all_eq_true, List.mem_range] at hv1
    rcases hv1 with hno | ⟨_, hinj⟩
    · exact absurd hv1_mem (by simpa [inVFb] using hno)
    · have h2 := hinj v₂.1.1 v₂.1.isLt
      simp only [decide_eq_true_eq] at h2
      rcases h2 with (hveq | hv2no) | hneq
      · exact hne (Subtype.ext (Fin.ext hveq.symm))
      · exact absurd hv2_mem (by simpa [inVFb] using hv2no)
      · rw [eqBits_eq_decide, hα_val v₁, hα_val v₂, heq] at hneq
        simp at hneq
  have hcard_E : (Finset.univ.filter fun e ↦ inEFb e = true).card =
      ((List.range nE).filter fun e ↦ eqBits (wTokBits w e) [true]).length := by
    have h1 : (Finset.univ.filter fun e ↦ inEFb e = true).card =
        ∑ e : Fin nE, if eqBits (wTokBits w e.1) [true] then 1 else 0 := by
      rw [Finset.card_filter]
    rw [h1, Fin.sum_univ_eq_sum_range (fun e ↦ if eqBits (wTokBits w e) [true] then 1 else 0) nE]
    clear h1
    induction nE with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.filter_append, List.length_append, Finset.sum_range_succ, ih]
      by_cases hk : eqBits (wTokBits w k) [true] = true <;> simp [hk]
  have hcard_V : (Finset.univ.filter fun v ↦ inVFb v = true).card =
      ((List.range nV).filter fun v ↦ eqBits (wTokBits w (2 * nE + v)) [true]).length := by
    have h1 : (Finset.univ.filter fun v ↦ inVFb v = true).card =
        ∑ v : Fin nV, if eqBits (wTokBits w (2 * nE + v.1)) [true] then 1 else 0 := by
      rw [Finset.card_filter]
    rw [h1, Fin.sum_univ_eq_sum_range
      (fun v ↦ if eqBits (wTokBits w (2 * nE + v)) [true] then 1 else 0) nV]
    clear h1
    induction nV with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.filter_append, List.length_append, Finset.sum_range_succ, ih]
      by_cases hk : eqBits (wTokBits w (2 * nE + k)) [true] = true <;> simp [hk]
  have hF_size : F.size = nV - 1 := by
    change (Finset.univ.filter fun e ↦ inEFb e = true).card +
      (Finset.univ.filter fun v ↦ inVFb v = true).card = nV - 1
    rw [hcard_E, hcard_V]
    dsimp only [nV, nE]
    omega
  let dist (v : Fin nV) : ℕ := evalBits (wTokBits w (2 * nE + 3 * nV + v.1))
  have hdist_zero : dist ⟨0, G.numV_pos⟩ = 0 := by
    rw [eqBits_eq_decide] at hdist0
    simpa [dist] using decide_eq_true_iff.mp hdist0
  have hF_tree : IsAlphaTree G.toNetwork F :=
    isAlphaTree_of_dist G F α hα_inj (fun v ↦ ⟨hα_notmem v, hα_end v⟩) hF_size dist hdist_zero
      fun v hv ↦ by
      have hs := hdistStep v.1 v.isLt
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true,
        List.mem_range, decide_eq_true_eq] at hs
      rcases hs with hv0 | ⟨⟨hpos, _⟩, ⟨e, heLt, heS, u, huLt, hend, hdu⟩⟩
      · exact absurd (Fin.ext hv0) hv
      · refine ⟨?_, ⟨e, heLt⟩, ?_, ?_⟩
        · rw [cmpBits_eq_decide, evalBits_cons, evalBits_nil] at hpos
          have h1 : 1 ≤ evalBits (wTokBits w (2 * G.numE + 3 * G.numV + v.1)) := by
            simpa using decide_eq_true_iff.mp hpos
          change 0 < evalBits (wTokBits w (2 * G.numE + 3 * G.numV + v.1))
          omega
        · rcases heS with hEF | ⟨v', hv'Lt, hv'mem, hv'a⟩
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEF⟩)
          · refine Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨⟨⟨v', hv'Lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'mem⟩⟩,
                Finset.mem_univ _, ?_⟩)
            rw [eqBits_eq_decide, evalBits_encodeBinaryNat] at hv'a
            exact Fin.ext ((hα_val _).symm.trans (decide_eq_true_iff.mp hv'a))
        · rw [eqBits_eq_decide, evalBits_addBits, evalBits_cons, evalBits_nil] at hdu
          have hdu_eq : dist ⟨u, huLt⟩ + 1 = dist v := by
            simpa [dist] using decide_eq_true_iff.mp hdu
          rcases hend with ⟨hs, hd⟩ | ⟨hd, hs⟩
          · left
            have h0 := ratNetworkTokens_get_edge_slice G ⟨e, heLt⟩ 0 (by omega)
            simp only [add_zero] at h0
            rw [eqBits_eq_decide, evalBits_gTokBits, h0, evalBits_encodeBinaryNat] at hs
            rw [eqBits_eq_decide, evalBits_gTokBits, ratNetworkTokens_get_edge_slice G
              ⟨e, heLt⟩ 1 (by omega), evalBits_encodeBinaryNat] at hd
            have hdu' : G.dst ⟨e, heLt⟩ = ⟨u, huLt⟩ :=
              Fin.ext (by simpa [edgeTokens_def] using decide_eq_true_iff.mp hd)
            exact ⟨Fin.ext (by simpa [edgeTokens_def] using decide_eq_true_iff.mp hs),
              by rw [hdu']; exact hdu_eq⟩
          · right
            have h0 := ratNetworkTokens_get_edge_slice G ⟨e, heLt⟩ 0 (by omega)
            simp only [add_zero] at h0
            rw [eqBits_eq_decide, evalBits_gTokBits, ratNetworkTokens_get_edge_slice G
              ⟨e, heLt⟩ 1 (by omega), evalBits_encodeBinaryNat] at hd
            rw [eqBits_eq_decide, evalBits_gTokBits, h0, evalBits_encodeBinaryNat] at hs
            have hsu' : G.src ⟨e, heLt⟩ = ⟨u, huLt⟩ :=
              Fin.ext (by simpa [edgeTokens_def] using decide_eq_true_iff.mp hs)
            exact ⟨Fin.ext (by simpa [edgeTokens_def] using decide_eq_true_iff.mp hd),
              by rw [hsu']; exact hdu_eq⟩
  let q₁ := qRatOfW G w false
  let q₂ := qRatOfW G w true
  have hq₁₀ : q₁ ⟨0, G.numV_pos⟩ = 0 := by
    have h1 := hnorm.1
    rw [eqBits_eq_decide, evalBits_nil] at h1
    simp [q₁, qRatOfW, decide_eq_true_iff.mp h1]
  have hq₂₀ : q₂ ⟨0, G.numV_pos⟩ = 0 := by
    have h2 := hnorm.2
    rw [eqBits_eq_decide, evalBits_nil] at h2
    simp [q₂, qRatOfW, decide_eq_true_iff.mp h2]
  have hq_ne : q₁ ≠ q₂ := by
    rcases hdiff with ⟨v, hvLt, hvne⟩
    rw [Bool.not_eq_true', sEq_eq_decide, evalSigned_sMul, evalSigned_sMul, evalSigned_sFromBit,
      evalSigned_sFromBit, decide_eq_false_iff_not] at hvne
    simp only [evalSigned_def, evalBits_nil, Nat.cast_zero, sub_zero] at hvne
    intro heq
    have hv := congrFun heq ⟨v, hvLt⟩
    have hd1 : ((evalBits (wTokBits w (potBase nV nE false + 3 * v + 2)) : ℤ) : ℚ) ≠ 0 := by
      have := hden false ⟨v, hvLt⟩; positivity
    have hd2 : ((evalBits (wTokBits w (potBase nV nE true + 3 * v + 2)) : ℤ) : ℚ) ≠ 0 := by
      have := hden true ⟨v, hvLt⟩; positivity
    dsimp only [q₁, q₂, qRatOfW] at hv
    rw [div_eq_div_iff hd1 hd2] at hv
    exact hvne (by exact_mod_cast hv)
  let x₁ : Fin nV → ℝ := fun u ↦ (q₁ u : ℝ)
  let x₂ : Fin nV → ℝ := fun u ↦ (q₂ u : ℝ)
  let f₁ : Fin nE → ℝ := G.toNetwork.elasticityMatrixᵀ *ᵥ x₁
  let f₂ : Fin nE → ℝ := G.toNetwork.elasticityMatrixᵀ *ᵥ x₂
  have hf_ne : f₁ ≠ f₂ := by
    intro heq
    have hker : G.toNetwork.elasticityMatrixᵀ *ᵥ (x₁ - x₂) = 0 := by
      dsimp only [f₁, f₂] at heq
      rw [Matrix.mulVec_sub, heq, sub_self]
    obtain ⟨c, hc⟩ := ((G.toNetwork.kernel_equivalence (x₁ - x₂)).out 2 4).mp hker
    have hc0 : c = 0 := by
      have h0 := congrFun hc ⟨0, G.numV_pos⟩
      simp [x₁, x₂, hq₁₀, hq₂₀] at h0
      exact h0.symm
    have hx_eq : x₁ = x₂ := funext fun u ↦ by
      have hu := congrFun hc u
      rw [Pi.sub_apply, hc0] at hu
      linarith
    exact hq_ne (funext fun u ↦ Rat.cast_injective (congrFun hx_eq u))
  have hpot_ok (which : Bool) (hpot : checkPotentialBits G w which = true) :
      let f := G.toNetwork.elasticityMatrixᵀ *ᵥ (fun u ↦ (qRatOfW G w which u : ℝ))
      f ∈ G.toNetwork.diffFlowPolytope ∧
      (∀ e ∈ F.edgeSet,
        if !(eqBits (wTokBits w (nE + e.1)) [true]) then
          (f e : EReal) = (G.toNetwork.fLower e : EReal)
        else (f e : EReal) = (G.toNetwork.fUpper e : EReal)) ∧
      (∀ v ∈ F.vertexSet,
        if !(eqBits (wTokBits w (2 * nE + nV + v.1)) [true]) then
          ((-(G.toNetwork.incidenceMatrix *ᵥ f) v : ℝ) : EReal) = (G.toNetwork.pLower v : EReal)
        else ((-(G.toNetwork.incidenceMatrix *ᵥ f) v : ℝ) : EReal) =
          (G.toNetwork.pUpper v : EReal)) := by
    intro f
    simp only [checkPotentialBits_def, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hpot
    have hdTotal_pos : 1 ≤ gDENat G * gDVNat G w which :=
      Nat.mul_pos (gDENat_pos G) (Finset.prod_pos fun u _ ↦ hden which u)
    have hdE := evalBits_gDTotalBits G w which
    have hb_edge (e : Fin nE) :
        (G.toNetwork.fLower e : EReal) ≤ (f e : EReal) ∧
        (f e : EReal) ≤ (G.toNetwork.fUpper e : EReal) ∧
        (e ∈ F.edgeSet →
          if !(eqBits (wTokBits w (nE + e.1)) [true]) then
            (f e : EReal) = (G.toNetwork.fLower e : EReal)
          else (f e : EReal) = (G.toNetwork.fUpper e : EReal)) := by
      have he := hpot.1 e.1 e.isLt
      simp only [checkPotentialEdge_def, Bool.and_eq_true] at he
      rcases he with ⟨⟨hlo, hhi⟩, htight⟩
      have hf_scale : (evalSigned (gFScaledBits G w which e.1) : ℝ) /
          ((gDENat G * gDVNat G w which : ℕ) : ℝ) = f e := by
        have hq := congrArg (Rat.cast : ℚ → ℝ) (evalSigned_gFScaledBits G w which e (hden which))
        have hdp : ((gDENat G * gDVNat G w which : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by omega)
        rw [div_eq_iff hdp]
        simpa [f, Network.elasticityMatrix_transpose_mulVec_apply, mul_comm] using hq
      have htok_eq (j : ℕ) (hj : j < 13) :
          gTokBits G (2 + 13 * e.1 + j) = encodeBinaryNat ((edgeTokens G e).getD j 0) := by
        rw [gTokBits_eq_encodeBinaryNat, ratNetworkTokens_get_edge_slice G e j hj]
      have hFL : (withBotRatTokens (G.fLower e)).getD 0 0 = (edgeTokens G e).getD 5 0 ∧
          (withBotRatTokens (G.fLower e)).getD 1 0 = (edgeTokens G e).getD 6 0 ∧
          (withBotRatTokens (G.fLower e)).getD 2 0 = (edgeTokens G e).getD 7 0 ∧
          (withBotRatTokens (G.fLower e)).getD 3 0 = (edgeTokens G e).getD 8 0 := by
        cases hfl : G.fLower e <;> cases hfu : G.fUpper e <;>
          simp [hfl, hfu, edgeTokens_def, ratTokens_def]
      have hFU : (withTopRatTokens (G.fUpper e)).getD 0 0 = (edgeTokens G e).getD 9 0 ∧
          (withTopRatTokens (G.fUpper e)).getD 1 0 = (edgeTokens G e).getD 10 0 ∧
          (withTopRatTokens (G.fUpper e)).getD 2 0 = (edgeTokens G e).getD 11 0 ∧
          (withTopRatTokens (G.fUpper e)).getD 3 0 = (edgeTokens G e).getD 12 0 := by
        cases hfl : G.fLower e <;> cases hfu : G.fUpper e <;>
          simp [hfl, hfu, edgeTokens_def, ratTokens_def]
      have hbrL := withBotRat_tokens_bridge (gFScaledBits G w which e.1)
        (gDENat G * gDVNat G w which) hdTotal_pos (G.fLower e)
      have hbrU := withTopRat_tokens_bridge (gFScaledBits G w which e.1)
        (gDENat G * gDVNat G w which) hdTotal_pos (G.fUpper e)
      refine ⟨?_, ?_, fun heF ↦ ?_⟩
      · have hlo' : checkLowerBoundBits (gFScaledBits G w which e.1)
            (encodeBinaryNat (gDENat G * gDVNat G w which))
            (encodeBinaryNat ((withBotRatTokens (G.fLower e)).getD 0 0))
            (encodeBinaryNat ((withBotRatTokens (G.fLower e)).getD 1 0))
            (encodeBinaryNat ((withBotRatTokens (G.fLower e)).getD 2 0))
            (encodeBinaryNat ((withBotRatTokens (G.fLower e)).getD 3 0)) = true := by
          rw [hFL.1, hFL.2.1, hFL.2.2.1, hFL.2.2.2, ← htok_eq 5 (by omega),
            ← htok_eq 6 (by omega), ← htok_eq 7 (by omega), ← htok_eq 8 (by omega),
            ← checkLowerBoundBits_congr_d _ _ _ _ _ _ _
              (hdE.trans (evalBits_encodeBinaryNat _).symm)]
          exact hlo
        have h1 := hbrL.1.mp hlo'
        rw [hf_scale] at h1; exact h1
      · have hhi' : checkUpperBoundBits (gFScaledBits G w which e.1)
            (encodeBinaryNat (gDENat G * gDVNat G w which))
            (encodeBinaryNat ((withTopRatTokens (G.fUpper e)).getD 0 0))
            (encodeBinaryNat ((withTopRatTokens (G.fUpper e)).getD 1 0))
            (encodeBinaryNat ((withTopRatTokens (G.fUpper e)).getD 2 0))
            (encodeBinaryNat ((withTopRatTokens (G.fUpper e)).getD 3 0)) = true := by
          rw [hFU.1, hFU.2.1, hFU.2.2.1, hFU.2.2.2, ← htok_eq 9 (by omega),
            ← htok_eq 10 (by omega), ← htok_eq 11 (by omega), ← htok_eq 12 (by omega),
            ← checkUpperBoundBits_congr_d _ _ _ _ _ _ _
              (hdE.trans (evalBits_encodeBinaryNat _).symm)]
          exact hhi
        have h1 := hbrU.1.mp hhi'
        rw [hf_scale] at h1; exact h1
      · have hmem : eqBits (wTokBits w e.1) [true] = true := (Finset.mem_filter.mp heF).2
        rw [Bool.or_eq_true, Bool.not_eq_true', hmem] at htight
        rcases htight with hno | htight
        · exact absurd hno (by decide)
        · split_ifs at htight ⊢ with hside
          · have ht0 : checkTightBoundBits (gFScaledBits G w which e.1)
                (encodeBinaryNat (gDENat G * gDVNat G w which))
                (encodeBinaryNat ((withBotRatTokens (G.fLower e)).getD 0 0))
                (encodeBinaryNat ((withBotRatTokens (G.fLower e)).getD 1 0))
                (encodeBinaryNat ((withBotRatTokens (G.fLower e)).getD 2 0))
                (encodeBinaryNat ((withBotRatTokens (G.fLower e)).getD 3 0)) = true := by
              rw [hFL.1, hFL.2.1, hFL.2.2.1, hFL.2.2.2, ← htok_eq 5 (by omega),
                ← htok_eq 6 (by omega), ← htok_eq 7 (by omega), ← htok_eq 8 (by omega),
                ← checkTightBoundBits_congr_d _ _ _ _ _ _ _
                  (hdE.trans (evalBits_encodeBinaryNat _).symm)]
              exact htight
            have h1 := hbrL.2.mp ht0
            rw [hf_scale] at h1; exact h1
          · have ht1 : checkTightBoundBits (gFScaledBits G w which e.1)
                (encodeBinaryNat (gDENat G * gDVNat G w which))
                (encodeBinaryNat ((withTopRatTokens (G.fUpper e)).getD 0 0))
                (encodeBinaryNat ((withTopRatTokens (G.fUpper e)).getD 1 0))
                (encodeBinaryNat ((withTopRatTokens (G.fUpper e)).getD 2 0))
                (encodeBinaryNat ((withTopRatTokens (G.fUpper e)).getD 3 0)) = true := by
              rw [hFU.1, hFU.2.1, hFU.2.2.1, hFU.2.2.2, ← htok_eq 9 (by omega),
                ← htok_eq 10 (by omega), ← htok_eq 11 (by omega), ← htok_eq 12 (by omega),
                ← checkTightBoundBits_congr_d _ _ _ _ _ _ _
                  (hdE.trans (evalBits_encodeBinaryNat _).symm)]
              exact htight
            have h1 := hbrU.2.mp ht1
            rw [hf_scale] at h1; exact h1
    have hb_vert (v : Fin nV) :
        (G.toNetwork.pLower v : EReal) ≤ ((-(G.toNetwork.incidenceMatrix *ᵥ f) v : ℝ) : EReal) ∧
        ((-(G.toNetwork.incidenceMatrix *ᵥ f) v : ℝ) : EReal) ≤ (G.toNetwork.pUpper v : EReal) ∧
        (v ∈ F.vertexSet →
          if !(eqBits (wTokBits w (2 * nE + nV + v.1)) [true]) then
            ((-(G.toNetwork.incidenceMatrix *ᵥ f) v : ℝ) : EReal) = (G.toNetwork.pLower v : EReal)
          else ((-(G.toNetwork.incidenceMatrix *ᵥ f) v : ℝ) : EReal) =
            (G.toNetwork.pUpper v : EReal)) := by
      have hv := hpot.2 v.1 v.isLt
      simp only [checkPotentialVert_def, Bool.and_eq_true] at hv
      rcases hv with ⟨⟨hlo, hhi⟩, htight⟩
      have hbal_scale : (evalSigned (gBalScaledBits G w which v.1) : ℝ) /
          ((gDENat G * gDVNat G w which : ℕ) : ℝ) = -(G.toNetwork.incidenceMatrix *ᵥ f) v := by
        have hq := evalSigned_gBalScaledBits G w which v (hden which)
        have hdp : ((gDENat G * gDVNat G w which : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by omega)
        rw [div_eq_iff hdp]
        simpa [f, mul_comm] using hq
      have htok_eq (j : ℕ) (hj : j < 8) :
          gTokBits G (2 + 13 * nE + 8 * v.1 + j) =
            encodeBinaryNat ((vertexTokens G v).getD j 0) := by
        rw [gTokBits_eq_encodeBinaryNat, ratNetworkTokens_get_vertex_slice G v j hj]
      have hPL : (withBotRatTokens (G.pLower v)).getD 0 0 = (vertexTokens G v).getD 0 0 ∧
          (withBotRatTokens (G.pLower v)).getD 1 0 = (vertexTokens G v).getD 1 0 ∧
          (withBotRatTokens (G.pLower v)).getD 2 0 = (vertexTokens G v).getD 2 0 ∧
          (withBotRatTokens (G.pLower v)).getD 3 0 = (vertexTokens G v).getD 3 0 := by
        cases hpl : G.pLower v <;> cases hpu : G.pUpper v <;>
          simp [hpl, hpu, vertexTokens_def, ratTokens_def]
      have hPU : (withTopRatTokens (G.pUpper v)).getD 0 0 = (vertexTokens G v).getD 4 0 ∧
          (withTopRatTokens (G.pUpper v)).getD 1 0 = (vertexTokens G v).getD 5 0 ∧
          (withTopRatTokens (G.pUpper v)).getD 2 0 = (vertexTokens G v).getD 6 0 ∧
          (withTopRatTokens (G.pUpper v)).getD 3 0 = (vertexTokens G v).getD 7 0 := by
        cases hpl : G.pLower v <;> cases hpu : G.pUpper v <;>
          simp [hpl, hpu, vertexTokens_def, ratTokens_def]
      have hbrL := withBotRat_tokens_bridge (gBalScaledBits G w which v.1)
        (gDENat G * gDVNat G w which) hdTotal_pos (G.pLower v)
      have hbrU := withTopRat_tokens_bridge (gBalScaledBits G w which v.1)
        (gDENat G * gDVNat G w which) hdTotal_pos (G.pUpper v)
      refine ⟨?_, ?_, fun hvF ↦ ?_⟩
      · have hlo' : checkLowerBoundBits (gBalScaledBits G w which v.1)
            (encodeBinaryNat (gDENat G * gDVNat G w which))
            (encodeBinaryNat ((withBotRatTokens (G.pLower v)).getD 0 0))
            (encodeBinaryNat ((withBotRatTokens (G.pLower v)).getD 1 0))
            (encodeBinaryNat ((withBotRatTokens (G.pLower v)).getD 2 0))
            (encodeBinaryNat ((withBotRatTokens (G.pLower v)).getD 3 0)) = true := by
          rw [hPL.1, hPL.2.1, hPL.2.2.1, hPL.2.2.2, ← htok_eq 0 (by omega),
            ← htok_eq 1 (by omega), ← htok_eq 2 (by omega), ← htok_eq 3 (by omega),
            ← checkLowerBoundBits_congr_d _ _ _ _ _ _ _
              (hdE.trans (evalBits_encodeBinaryNat _).symm)]
          exact hlo
        have h1 := hbrL.1.mp hlo'
        rw [hbal_scale] at h1; exact h1
      · have hhi' : checkUpperBoundBits (gBalScaledBits G w which v.1)
            (encodeBinaryNat (gDENat G * gDVNat G w which))
            (encodeBinaryNat ((withTopRatTokens (G.pUpper v)).getD 0 0))
            (encodeBinaryNat ((withTopRatTokens (G.pUpper v)).getD 1 0))
            (encodeBinaryNat ((withTopRatTokens (G.pUpper v)).getD 2 0))
            (encodeBinaryNat ((withTopRatTokens (G.pUpper v)).getD 3 0)) = true := by
          rw [hPU.1, hPU.2.1, hPU.2.2.1, hPU.2.2.2, ← htok_eq 4 (by omega),
            ← htok_eq 5 (by omega), ← htok_eq 6 (by omega), ← htok_eq 7 (by omega),
            ← checkUpperBoundBits_congr_d _ _ _ _ _ _ _
              (hdE.trans (evalBits_encodeBinaryNat _).symm)]
          exact hhi
        have h1 := hbrU.1.mp hhi'
        rw [hbal_scale] at h1; exact h1
      · have hmem : eqBits (wTokBits w (2 * nE + v.1)) [true] = true :=
          (Finset.mem_filter.mp hvF).2
        rw [Bool.or_eq_true, Bool.not_eq_true', hmem] at htight
        rcases htight with hno | htight
        · exact absurd hno (by decide)
        · split_ifs at htight ⊢ with hside
          · have ht0 : checkTightBoundBits (gBalScaledBits G w which v.1)
                (encodeBinaryNat (gDENat G * gDVNat G w which))
                (encodeBinaryNat ((withBotRatTokens (G.pLower v)).getD 0 0))
                (encodeBinaryNat ((withBotRatTokens (G.pLower v)).getD 1 0))
                (encodeBinaryNat ((withBotRatTokens (G.pLower v)).getD 2 0))
                (encodeBinaryNat ((withBotRatTokens (G.pLower v)).getD 3 0)) = true := by
              rw [hPL.1, hPL.2.1, hPL.2.2.1, hPL.2.2.2, ← htok_eq 0 (by omega),
                ← htok_eq 1 (by omega), ← htok_eq 2 (by omega), ← htok_eq 3 (by omega),
                ← checkTightBoundBits_congr_d _ _ _ _ _ _ _
                  (hdE.trans (evalBits_encodeBinaryNat _).symm)]
              exact htight
            have h1 := hbrL.2.mp ht0
            rw [hbal_scale] at h1; exact h1
          · have ht1 : checkTightBoundBits (gBalScaledBits G w which v.1)
                (encodeBinaryNat (gDENat G * gDVNat G w which))
                (encodeBinaryNat ((withTopRatTokens (G.pUpper v)).getD 0 0))
                (encodeBinaryNat ((withTopRatTokens (G.pUpper v)).getD 1 0))
                (encodeBinaryNat ((withTopRatTokens (G.pUpper v)).getD 2 0))
                (encodeBinaryNat ((withTopRatTokens (G.pUpper v)).getD 3 0)) = true := by
              rw [hPU.1, hPU.2.1, hPU.2.2.1, hPU.2.2.2, ← htok_eq 4 (by omega),
                ← htok_eq 5 (by omega), ← htok_eq 6 (by omega), ← htok_eq 7 (by omega),
                ← checkTightBoundBits_congr_d _ _ _ _ _ _ _
                  (hdE.trans (evalBits_encodeBinaryNat _).symm)]
              exact htight
            have h1 := hbrU.2.mp ht1
            rw [hbal_scale] at h1; exact h1
    refine ⟨(Network.mem_diffFlowPolytope_iff G.toNetwork f).mpr ⟨⟨_, rfl⟩, ?_⟩,
      fun e he ↦ (hb_edge e).2.2 he, fun v hv ↦ (hb_vert v).2.2 hv⟩
    exact ⟨fun v ↦ ⟨(hb_vert v).1, (hb_vert v).2.1⟩, fun e ↦ ⟨(hb_edge e).1, (hb_edge e).2.1⟩⟩
  obtain ⟨hf₁, hE₁, hV₁⟩ := hpot_ok false hpot1
  obtain ⟨hf₂, hE₂, hV₂⟩ := hpot_ok true hpot2
  let f : Fin nE → ℝ := (1 / 2 : ℝ) • f₁ + (1 / 2 : ℝ) • f₂
  have hf_mem : f ∈ G.toNetwork.diffFlowPolytope :=
    G.toNetwork.convex_diffFlowPolytope hf₁ hf₂ (by norm_num) (by norm_num) (by norm_num)
  have hconf : ConformsWith G.toNetwork F f := by
    refine ⟨fun e he ↦ ?_, fun v hv ↦ ?_⟩
    · have h1 := hE₁ e he; have h2 := hE₂ e he
      split_ifs at h1 h2
      · left; simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        cases hbot : G.toNetwork.fLower e with
        | bot =>
          rw [hbot] at h1
          exact absurd h1 (EReal.coe_ne_bot _)
        | coe r =>
          simp only [hbot, withBotToEReal_coe, EReal.coe_eq_coe_iff] at h1 h2 ⊢
          linarith
      · right; simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        cases htop : G.toNetwork.fUpper e with
        | top =>
          rw [htop] at h1
          exact absurd h1 (EReal.coe_ne_top _)
        | coe r =>
          simp only [htop, withTopToEReal_coe, EReal.coe_eq_coe_iff] at h1 h2 ⊢
          linarith
    · have h1 := hV₁ v hv; have h2 := hV₂ v hv
      have hbal_f : -(G.toNetwork.incidenceMatrix *ᵥ f) v =
          (1 / 2 : ℝ) * (-(G.toNetwork.incidenceMatrix *ᵥ f₁) v) +
          (1 / 2 : ℝ) * (-(G.toNetwork.incidenceMatrix *ᵥ f₂) v) := by
        simp [f, Matrix.mulVec_add, Matrix.mulVec_smul]; ring
      split_ifs at h1 h2
      · left
        cases hbot : G.toNetwork.pLower v with
        | bot =>
          rw [hbot] at h1
          exact absurd h1 (EReal.coe_ne_bot _)
        | coe r =>
          simp only [hbot, withBotToEReal_coe, EReal.coe_eq_coe_iff] at h1 h2 ⊢
          linarith
      · right
        cases htop : G.toNetwork.pUpper v with
        | top =>
          rw [htop] at h1
          exact absurd h1 (EReal.coe_ne_top _)
        | coe r =>
          simp only [htop, withTopToEReal_coe, EReal.coe_eq_coe_iff] at h1 h2 ⊢
          linarith
  have hnot_ext : f ∉ Set.extremePoints ℝ G.toNetwork.diffFlowPolytope := by
    intro hmem
    have hopen : f ∈ openSegment ℝ f₁ f₂ :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have h1 := (mem_extremePoints_iff_left.mp hmem).2 f₁ hf₁ f₂ hf₂ hopen
    have h2 := (mem_extremePoints_iff_left.mp hmem).2 f₂ hf₂ f₁ hf₁
      (by rw [openSegment_symm]; exact hopen)
    exact hf_ne (h1.trans h2.symm)
  exact ⟨F, f, hf_mem, hF_tree, hconf, hnot_ext⟩

end Soundness

end Papers.arxiv_2308_07396
