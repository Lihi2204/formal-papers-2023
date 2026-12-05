module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Camillo, Víctor H. Cervantes,
   "Measures of contextuality in cyclic systems and the negative probabilities measure CNT3",
   arXiv:2305.16574 (v1), https://arxiv.org/abs/2305.16574v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16574.LinearPrograms
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Max

/-!
# Cycle-Indexed Incidence Rows and Inductive Nonnegative Cycle Gluing

Cycle-indexed presentation of the `2n` variables and alternating bunch-connection edges of a
rank-$n$ cyclic system, together with the general inductive nonnegative cycle-gluing theorem on
`Fin M` ($M \ge 2$) under marginal consistency and odd-subset Bell inequalities, supporting
Section 1.2 and Section 2 of Giulio Camillo and Víctor H. Cervantes, *"Measures of contextuality in
cyclic systems and the negative probabilities measure CNT3"* (`arXiv:2305.16574v1`,
`main.tex`) under standard Lean axioms.

## Main declarations

- **Cycle-indexed vertices and edges**: `cycleVertex`, `cycleVertexEquiv`, `cycleVertex_bijective`,
  `cycleEdgeRow`, `cycleEdgeRow_holds`, `cycleEdgeRow_two_mul`, `cycleEdgeRow_two_mul_add_one`,
  `cycleEdgeProb`, `cycleEdgeProb_nonneg`, `cycleEdgeProb_fst_sum`, `cycleEdgeProb_snd_sum`,
  `sum_cycleEdgeProb`, `cycleEdgeProb_snd_eq_succ_fst`, `cycleEdgeProb_pred_snd_eq_fst`,
  `fullIncidence_mulVec_eq_of_cycleEdgeRow`.
- **Inductive nonnegative cycle gluing**: `cycle_gluing`.

## Source correspondence

- Section 1.2: alternating $2n$-cycle structure of bunches and multimaximal connections and
  full incidence matrix reconstruction.
- Section 2: existence of global nonnegative couplings for marginally
  consistent cyclic binary edge distributions satisfying odd-cycle inequalities.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_16574

open scoped BigOperators Matrix

section CycleIndexing

/-- Map the `2n` vertices `j : ZMod (2 * n)` around the alternating bunch-connection cycle to the
variable index `(k, side) : ZMod n × Bool`, sending `2k ↦ (k, false)` and `2k + 1 ↦ (k, true)`. -/
def cycleVertex {n : ℕ} (j : ZMod (2 * n)) : ZMod n × Bool :=
  if Even j.val then (((j.val / 2 : ℕ) : ZMod n), false) else (((j.val / 2 : ℕ) : ZMod n), true)

lemma cycleVertex_def {n : ℕ} (j : ZMod (2 * n)) :
    cycleVertex j = if Even j.val then (((j.val / 2 : ℕ) : ZMod n), false)
      else (((j.val / 2 : ℕ) : ZMod n), true) := by rfl

/-- Explicit bijection between the `2n` cycle positions `ZMod (2 * n)` and the cyclic variable
indices `ZMod n × Bool`. -/
def cycleVertexEquiv {n : ℕ} [NeZero n] : ZMod (2 * n) ≃ ZMod n × Bool where
  toFun := cycleVertex
  invFun p := if p.2 then (2 * p.1.val + 1 : ℕ) else (2 * p.1.val : ℕ)
  left_inv j := by
    have hj : j.val < 2 * n := ZMod.val_lt j
    have hdiv : ((j.val / 2 : ℕ) : ZMod n).val = j.val / 2 := ZMod.val_natCast_of_lt (by omega)
    rw [cycleVertex_def]
    split_ifs with he
    · simp only [Bool.false_eq_true, ↓reduceIte, hdiv]
      obtain ⟨m, hm⟩ := he
      rw [show 2 * (j.val / 2) = j.val by omega, ZMod.natCast_zmod_val]
    · simp only [↓reduceIte, hdiv]
      rw [Nat.not_even_iff] at he
      rw [show 2 * (j.val / 2) + 1 = j.val by omega, ZMod.natCast_zmod_val]
  right_inv := by
    rintro ⟨k, side⟩
    have hk : k.val < n := ZMod.val_lt k
    cases side
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [cycleVertex_def]
      have hv : ((2 * k.val : ℕ) : ZMod (2 * n)).val = 2 * k.val :=
        ZMod.val_natCast_of_lt (by omega)
      have he : Even (2 * k.val) := ⟨k.val, by omega⟩
      simp only [hv, he, ↓reduceIte, Nat.mul_div_right _ zero_lt_two, ZMod.natCast_zmod_val]
    · simp only [↓reduceIte]; rw [cycleVertex_def]
      have hv : ((2 * k.val + 1 : ℕ) : ZMod (2 * n)).val = 2 * k.val + 1 :=
        ZMod.val_natCast_of_lt (by omega)
      have ho : ¬ Even (2 * k.val + 1) := by rintro ⟨m, hm⟩; omega
      simp only [hv, ho, ↓reduceIte, show (2 * k.val + 1) / 2 = k.val by omega,
        ZMod.natCast_zmod_val]

@[simp]
lemma cycleVertexEquiv_apply {n : ℕ} [NeZero n] (j : ZMod (2 * n)) :
    cycleVertexEquiv j = cycleVertex j := by rfl

/-- Bijectivity of `cycleVertex` between `ZMod (2 * n)` and `ZMod n × Bool`. -/
theorem cycleVertex_bijective {n : ℕ} [NeZero n] : Function.Bijective (@cycleVertex n) :=
  cycleVertexEquiv.bijective

/-- Row of `FullRow n` representing the joint outcome `(a, b)` along directed cycle edge `e` from
`cycleVertex e` to `cycleVertex (e + 1)`. -/
def cycleEdgeRow {n : ℕ} (e : ZMod (2 * n)) (a b : Bool) : FullRow n :=
  if Even e.val then FullRow.bunch (e.val / 2 : ℕ) a b
  else FullRow.conn (((e.val / 2 : ℕ) : ZMod n) + 1) b a

lemma cycleEdgeRow_def {n : ℕ} (e : ZMod (2 * n)) (a b : Bool) :
    cycleEdgeRow e a b = if Even e.val then FullRow.bunch (e.val / 2 : ℕ) a b
      else FullRow.conn (((e.val / 2 : ℕ) : ZMod n) + 1) b a := by rfl

/-- Event membership for `cycleEdgeRow e a b` tests precisely `s (cycleVertex e) = a` and
`s (cycleVertex (e + 1)) = b`. -/
@[simp]
theorem cycleEdgeRow_holds {n : ℕ} [NeZero n] (e : ZMod (2 * n)) (a b : Bool) (s : CyclicState n) :
    (cycleEdgeRow e a b).holds s ↔ s (cycleVertex e) = a ∧ s (cycleVertex (e + 1)) = b := by
  rw [cycleEdgeRow_def, cycleVertex_def, cycleVertex_def]
  by_cases he : Even e.val
  · have he1 : ¬ Even (e + 1).val := by rw [even_zmod_two_mul_add_one]; exact not_not.mpr he
    simp only [he, he1, ↓reduceIte, FullRow.holds_bunch, div_two_zmod_two_mul_add_one_of_even e he]
  · have he1 : Even (e + 1).val := (even_zmod_two_mul_add_one e).mpr he
    simp only [he, he1, ↓reduceIte, FullRow.holds_conn, add_sub_cancel_right,
      div_two_zmod_two_mul_add_one_of_odd e he, and_comm]

/-- Every bunch row `FullRow.bunch k a b` appears as `cycleEdgeRow (2 * k.val) a b`. -/
theorem cycleEdgeRow_two_mul {n : ℕ} [NeZero n] (k : ZMod n) (a b : Bool) :
    cycleEdgeRow (2 * k.val : ℕ) a b = FullRow.bunch k a b := by
  have hk : k.val < n := ZMod.val_lt k
  have hv : ((2 * k.val : ℕ) : ZMod (2 * n)).val = 2 * k.val := ZMod.val_natCast_of_lt (by omega)
  have he : Even ((2 * k.val : ℕ) : ZMod (2 * n)).val := ⟨k.val, by omega⟩
  rw [cycleEdgeRow_def, ite_eq_left_iff.mpr fun h ↦ (h he).elim, hv,
    Nat.mul_div_right _ zero_lt_two, ZMod.natCast_zmod_val]

/-- Every connection row `FullRow.conn k a b` appears as `cycleEdgeRow (2 * (k - 1).val + 1) b a`.
-/
theorem cycleEdgeRow_two_mul_add_one {n : ℕ} [NeZero n] (k : ZMod n) (a b : Bool) :
    cycleEdgeRow (2 * (k - 1).val + 1 : ℕ) b a = FullRow.conn k a b := by
  have hk : (k - 1).val < n := ZMod.val_lt (k - 1)
  have hv : ((2 * (k - 1).val + 1 : ℕ) : ZMod (2 * n)).val = 2 * (k - 1).val + 1 :=
    ZMod.val_natCast_of_lt (by omega)
  have ho : ¬ Even ((2 * (k - 1).val + 1 : ℕ) : ZMod (2 * n)).val := by
    rw [hv]; rintro ⟨m, hm⟩; omega
  rw [cycleEdgeRow_def, ite_eq_right_iff.mpr fun h ↦ (ho h).elim, hv,
    show (2 * (k - 1).val + 1) / 2 = (k - 1).val by omega, ZMod.natCast_zmod_val, sub_add_cancel]

/-- Joint edge probability assigned by `R` (via bunches on even edges and multimaximal connections
on odd edges) to outcome `(a, b)` on directed cycle edge `e`. -/
noncomputable def cycleEdgeProb {n : ℕ} [NeZero n] (R : CyclicSystem n) (e : ZMod (2 * n))
    (a b : Bool) : ℝ := R.fullProbVec (cycleEdgeRow e a b)

lemma cycleEdgeProb_def {n : ℕ} [NeZero n] (R : CyclicSystem n) (e : ZMod (2 * n)) (a b : Bool) :
    cycleEdgeProb R e a b = R.fullProbVec (cycleEdgeRow e a b) := by rfl

/-- Nonnegativity of every cycle-edge joint probability entry. -/
theorem cycleEdgeProb_nonneg {n : ℕ} [NeZero n] (R : CyclicSystem n) (e : ZMod (2 * n))
    (a b : Bool) : 0 ≤ cycleEdgeProb R e a b := fullProbVec_nonneg R _

/-- First-coordinate marginal of `cycleEdgeProb R e` equals the marginal row at `cycleVertex e`. -/
theorem cycleEdgeProb_fst_sum {n : ℕ} [NeZero n] (R : CyclicSystem n)
    (e : ZMod (2 * n)) (a : Bool) :
    cycleEdgeProb R e a false + cycleEdgeProb R e a true =
      R.fullProbVec (FullRow.margin (cycleVertex e).1 (cycleVertex e).2 a) := by
  rw [cycleEdgeProb_def, cycleEdgeProb_def, cycleEdgeRow_def, cycleEdgeRow_def, cycleVertex_def]
  split_ifs with he
  · exact fullProbVec_bunch_fst_sum R _ a
  · simpa [add_sub_cancel_right] using
      fullProbVec_conn_snd_sum R (((e.val / 2 : ℕ) : ZMod n) + 1) a

/-- Second-coordinate marginal of `cycleEdgeProb R e` equals the marginal row at
`cycleVertex (e + 1)`. -/
theorem cycleEdgeProb_snd_sum {n : ℕ} [NeZero n] (R : CyclicSystem n)
    (e : ZMod (2 * n)) (b : Bool) :
    cycleEdgeProb R e false b + cycleEdgeProb R e true b =
      R.fullProbVec (FullRow.margin (cycleVertex (e + 1)).1 (cycleVertex (e + 1)).2 b) := by
  rw [cycleEdgeProb_def, cycleEdgeProb_def, cycleEdgeRow_def, cycleEdgeRow_def, cycleVertex_def]
  by_cases he : Even e.val
  · have he1 : ¬ Even (e + 1).val := by rw [even_zmod_two_mul_add_one]; exact not_not.mpr he
    simp only [he, he1, ↓reduceIte, div_two_zmod_two_mul_add_one_of_even e he]
    exact fullProbVec_bunch_snd_sum R _ b
  · have he1 : Even (e + 1).val := (even_zmod_two_mul_add_one e).mpr he
    simp only [he, he1, ↓reduceIte, div_two_zmod_two_mul_add_one_of_odd e he]
    exact fullProbVec_conn_fst_sum R _ b

/-- Every cycle-edge joint distribution sums to `1` over `Bool × Bool`. -/
theorem sum_cycleEdgeProb {n : ℕ} [NeZero n] (R : CyclicSystem n) (e : ZMod (2 * n)) :
    ∑ a : Bool, ∑ b : Bool, cycleEdgeProb R e a b = 1 := by
  simp only [Fintype.sum_bool]
  linarith [cycleEdgeProb_fst_sum R e false, cycleEdgeProb_fst_sum R e true,
    fullProbVec_margin_sum R (cycleVertex e).1 (cycleVertex e).2]

/-- Adjacent cycle edges `e` and `e + 1` share identical vertex marginals at `cycleVertex (e + 1)`.
-/
theorem cycleEdgeProb_snd_eq_succ_fst {n : ℕ} [NeZero n] (R : CyclicSystem n)
    (e : ZMod (2 * n)) (b : Bool) :
    cycleEdgeProb R e false b + cycleEdgeProb R e true b =
      cycleEdgeProb R (e + 1) b false + cycleEdgeProb R (e + 1) b true := by
  rw [cycleEdgeProb_snd_sum, cycleEdgeProb_fst_sum]

/-- Adjacent cycle edges `e - 1` and `e` share identical vertex marginals at `cycleVertex e`. -/
theorem cycleEdgeProb_pred_snd_eq_fst {n : ℕ} [NeZero n] (R : CyclicSystem n)
    (e : ZMod (2 * n)) (b : Bool) :
    cycleEdgeProb R (e - 1) false b + cycleEdgeProb R (e - 1) true b =
      cycleEdgeProb R e b false + cycleEdgeProb R e b true := by
  simpa [sub_add_cancel] using cycleEdgeProb_snd_eq_succ_fst R (e - 1) b

/-- Matching all `cycleEdgeRow` entries of `fullIncidenceMatrix n *ᵥ y` with `cycleEdgeProb R`
implies equality across all `12n` rows of `FullRow n`. -/
theorem fullIncidence_mulVec_eq_of_cycleEdgeRow {n : ℕ} [NeZero n] (R : CyclicSystem n)
    (y : CyclicState n → ℝ)
    (h : ∀ e a b, (fullIncidenceMatrix n *ᵥ y) (cycleEdgeRow e a b) = cycleEdgeProb R e a b) :
    fullIncidenceMatrix n *ᵥ y = R.fullProbVec := by
  have hbunch : ∀ k a b,
      (fullIncidenceMatrix n *ᵥ y) (FullRow.bunch k a b) =
        R.fullProbVec (FullRow.bunch k a b) := fun k a b ↦ by
    rw [← cycleEdgeRow_two_mul, ← cycleEdgeProb_def]; exact h (2 * k.val : ℕ) a b
  have hconn : ∀ k a b,
      (fullIncidenceMatrix n *ᵥ y) (FullRow.conn k a b) =
        R.fullProbVec (FullRow.conn k a b) := fun k a b ↦ by
    rw [← cycleEdgeRow_two_mul_add_one, ← cycleEdgeProb_def]; exact h (2 * (k - 1).val + 1 : ℕ) b a
  ext r; cases r with
  | bunch k a b => exact hbunch k a b
  | conn k a b => exact hconn k a b
  | margin k side val =>
    cases side
    · rw [← fullIncidenceMatrix_bunch_fst_sum, ← fullProbVec_bunch_fst_sum,
        hbunch k val false, hbunch k val true]
    · rw [← fullIncidenceMatrix_bunch_snd_sum, ← fullProbVec_bunch_snd_sum,
        hbunch k false val, hbunch k true val]

end CycleIndexing

section CycleGluing

private def pairBad (τ : Bool × Bool → ℝ) (inG : Bool) : ℝ :=
  ∑ p : Bool × Bool, if Bool.xor p.1 p.2 ≠ inG then τ p else 0

private lemma pairBad_false (τ : Bool × Bool → ℝ) :
    pairBad τ false = τ (false, true) + τ (true, false) := by
  simp [pairBad, Fintype.sum_prod_type]; ring

private lemma pairBad_true (τ : Bool × Bool → ℝ) :
    pairBad τ true = τ (false, false) + τ (true, true) := by
  simp [pairBad, Fintype.sum_prod_type]; ring

private lemma sum_pair_bool (τ : Bool × Bool → ℝ) :
    ∑ p : Bool × Bool, τ p =
      τ (false, false) + τ (false, true) + τ (true, false) + τ (true, true) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  ring

private def mkPairTable (T p q θ : ℝ) : Bool × Bool → ℝ
  | (false, false) => T - p - q + θ
  | (false, true) => q - θ
  | (true, false) => p - θ
  | (true, true) => θ

private lemma mkPairTable_nonneg {T p q θ : ℝ}
    (hlo : max 0 (p + q - T) ≤ θ) (hhi : θ ≤ min p q) (a b : Bool) :
    0 ≤ mkPairTable T p q θ (a, b) := by
  cases a <;> cases b <;> simp only [mkPairTable]
  · linarith [le_max_right 0 (p + q - T)]
  · linarith [min_le_right p q]
  · linarith [min_le_left p q]
  · linarith [le_max_left 0 (p + q - T)]

private lemma card_fin_succ_split {L : ℕ} (H : Finset (Fin (L + 1))) :
    H.card = (Finset.univ.filter fun i : Fin L ↦ i.castSucc ∈ H).card +
      if Fin.last L ∈ H then 1 else 0 := by
  have hH : H = Finset.univ.filter (fun x : Fin (L + 1) ↦ x ∈ H) := by simp
  conv_lhs => rw [hH]
  rw [Finset.card_filter, Fin.sum_univ_castSucc, ← Finset.card_filter]

private lemma chain_parity_bound :
    ∀ (L : ℕ) (T : ℝ) (p : Fin (L + 1) → ℝ) (chain : Fin L → Bool × Bool → ℝ),
      (∀ i a b, 0 ≤ chain i (a, b)) →
      (∀ i, ∑ x : Bool × Bool, chain i x = T) →
      (∀ i : Fin L, chain i (true, false) + chain i (true, true) = p i.castSucc) →
      (∀ i : Fin L, chain i (false, true) + chain i (true, true) = p i.succ) →
      ∀ G₀ : Finset (Fin L),
        (Even G₀.card → |p 0 - p (Fin.last L)| ≤
          ∑ i : Fin L, pairBad (chain i) (decide (i ∈ G₀))) ∧
        (Odd G₀.card → |p 0 + p (Fin.last L) - T| ≤
          ∑ i : Fin L, pairBad (chain i) (decide (i ∈ G₀)))
  | 0, _, _, _, _, _, _, _, G₀ => by
    rw [Finset.eq_empty_of_isEmpty G₀]; simp
  | L + 1, T, p, chain, hnn, hsum, hfst, hsnd, G₀ => by
    let G' : Finset (Fin L) := Finset.univ.filter fun i : Fin L ↦ i.castSucc ∈ G₀
    have hih := chain_parity_bound L T (fun v ↦ p v.castSucc) (fun i ↦ chain i.castSucc)
      (fun i a b ↦ hnn i.castSucc a b) (fun i ↦ hsum i.castSucc)
      (fun i ↦ hfst i.castSucc) (fun i ↦ hsnd i.castSucc) G'
    rw [Fin.castSucc_zero] at hih
    have hcard_split : G₀.card = G'.card + if Fin.last L ∈ G₀ then 1 else 0 :=
      card_fin_succ_split G₀
    rw [Fin.sum_univ_castSucc]
    simp only [show ∀ i : Fin L, decide (i.castSucc ∈ G₀) = decide (i ∈ G') from
      fun i ↦ by simp [G']]
    have hq : chain (Fin.last L) (true, false) + chain (Fin.last L) (true, true) =
        p (Fin.last L).castSucc := hfst (Fin.last L)
    have hr : chain (Fin.last L) (false, true) + chain (Fin.last L) (true, true) =
        p (Fin.last (L + 1)) := by simpa [Fin.succ_last] using hsnd (Fin.last L)
    have htot := sum_pair_bool (chain (Fin.last L)) ▸ hsum (Fin.last L)
    have h00 := hnn (Fin.last L) false false; have h01 := hnn (Fin.last L) false true
    have h10 := hnn (Fin.last L) true false; have h11 := hnn (Fin.last L) true true
    by_cases hlast : Fin.last L ∈ G₀
    · simp only [hlast, ↓reduceIte, decide_true, pairBad_true] at hcard_split ⊢
      have hedge : |p (Fin.last L).castSucc + p (Fin.last (L + 1)) - T| ≤
          chain (Fin.last L) (false, false) + chain (Fin.last L) (true, true) :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      refine ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩
      · have hodd' : Odd G'.card := by rw [Nat.even_iff] at hev; rw [Nat.odd_iff]; omega
        have h1 := abs_le.mp (hih.2 hodd'); have h2 := abs_le.mp hedge
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have hev' : Even G'.card := by rw [Nat.odd_iff] at hodd; rw [Nat.even_iff]; omega
        have h1 := abs_le.mp (hih.1 hev'); have h2 := abs_le.mp hedge
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    · simp only [hlast, ↓reduceIte, add_zero, decide_false, pairBad_false] at hcard_split ⊢
      have hedge : |p (Fin.last L).castSucc - p (Fin.last (L + 1))| ≤
          chain (Fin.last L) (false, true) + chain (Fin.last L) (true, false) :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      refine ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩
      · have h1 := abs_le.mp (hih.1 (hcard_split ▸ hev)); have h2 := abs_le.mp hedge
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have h1 := abs_le.mp (hih.2 (hcard_split ▸ hodd)); have h2 := abs_le.mp hedge
        exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma cycle_gluing_two {T : ℝ} (μ : Fin 2 → Bool × Bool → ℝ)
    (hnn : ∀ k a b, 0 ≤ μ k (a, b))
    (hsum : ∀ k, ∑ p : Bool × Bool, μ k p = T)
    (hmarg : ∀ (k : Fin 2) (b : Bool),
      μ k (false, b) + μ k (true, b) =
        μ ⟨(k.val + 1) % 2, Nat.mod_lt _ (by omega)⟩ (b, false) +
          μ ⟨(k.val + 1) % 2, Nat.mod_lt _ (by omega)⟩ (b, true))
    (hbell : ∀ G : Finset (Fin 2), Odd G.card →
      T ≤ ∑ k : Fin 2, ∑ p : Bool × Bool,
        if Bool.xor p.1 p.2 ≠ decide (k ∈ G) then μ k p else 0) :
    ∃ w : (Fin 2 → Bool) → ℝ,
      (∀ s, 0 ≤ w s) ∧
      ∀ (k : Fin 2) (a b : Bool),
        (∑ s : Fin 2 → Bool,
          if s k = a ∧ s ⟨(k.val + 1) % 2, Nat.mod_lt _ (by omega)⟩ = b then w s else 0) =
          μ k (a, b) := by
  have hm0 := fun b ↦ hmarg 0 b
  have hm1 := fun b ↦ hmarg 1 b
  simp only [Fin.val_zero, zero_add, Nat.mod_eq_of_lt (by decide : 1 < 2),
    show (⟨1, by omega⟩ : Fin 2) = 1 from rfl] at hm0
  simp only [Fin.val_one, Nat.mod_self,
    show (⟨0, by omega⟩ : Fin 2) = 0 from rfl] at hm1
  have hb0 := hbell {0} (by simp)
  have hb1 := hbell {1} (by simp)
  rw [Fin.sum_univ_two] at hb0 hb1
  change T ≤ pairBad (μ 0) (decide ((0 : Fin 2) ∈ ({0} : Finset (Fin 2)))) +
    pairBad (μ 1) (decide ((1 : Fin 2) ∈ ({0} : Finset (Fin 2)))) at hb0
  change T ≤ pairBad (μ 0) (decide ((0 : Fin 2) ∈ ({1} : Finset (Fin 2)))) +
    pairBad (μ 1) (decide ((1 : Fin 2) ∈ ({1} : Finset (Fin 2)))) at hb1
  simp only [Finset.mem_singleton, Fin.zero_eq_one_iff, Nat.reduceEqDiff, decide_true,
    decide_false, Fin.one_eq_zero_iff, pairBad_true, pairBad_false] at hb0 hb1
  have ht0 := sum_pair_bool (μ 0) ▸ hsum 0
  have ht1 := sum_pair_bool (μ 1) ▸ hsum 1
  have heq_swap : ∀ a b : Bool, μ 1 (b, a) = μ 0 (a, b) := by
    have h11 : μ 1 (true, true) = μ 0 (true, true) := by linarith [hm0 true, hm1 true]
    intro a b; cases a <;> cases b <;> linarith [hm0 false, hm0 true, hm1 false, hm1 true]
  let e2 : Bool × Bool ≃ (Fin 2 → Bool) :=
    { toFun := fun q k ↦ if k = 0 then q.1 else q.2
      invFun := fun s ↦ (s 0, s 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun s ↦ by funext k; fin_cases k <;> rfl }
  refine ⟨fun s ↦ μ 0 (s 0, s 1), fun s ↦ hnn 0 (s 0) (s 1), fun k a b ↦ ?_⟩
  rw [← Equiv.sum_comp e2, Fintype.sum_prod_type]
  fin_cases k
  · simp only [Fin.zero_eta, zero_add, Nat.mod_eq_of_lt (by decide : 1 < 2),
      show (⟨1, by omega⟩ : Fin 2) = 1 from rfl, e2, Equiv.coe_fn_mk, ↓reduceIte,
      Fin.one_eq_zero_iff, Nat.reduceEqDiff, Fintype.sum_bool]
    cases a <;> cases b <;> simp
  · simp only [Fin.mk_one, Nat.mod_self,
      show (⟨0, by omega⟩ : Fin 2) = 0 from rfl, e2, Equiv.coe_fn_mk, ↓reduceIte,
      Fin.one_eq_zero_iff, Nat.reduceEqDiff, Fintype.sum_bool]
    cases a <;> cases b <;> simp [heq_swap]

private lemma fiber_glue_step {K : ℕ} {ν : Bool × Bool → ℝ} {W : Bool → Bool → Bool → ℝ}
    {w' : (Fin (K + 1) → Bool) → ℝ} {μ_e1 μ_e2 : Bool × Bool → ℝ}
    (hw'_nn : ∀ s', 0 ≤ w' s') (hW_nn : ∀ x y z, 0 ≤ W x y z) (hν_nn : ∀ x y, 0 ≤ ν (x, y))
    (hW_z : ∀ x y, W x y false + W x y true = ν (x, y))
    (hW_y : ∀ x z, W x false z + W x true z = μ_e1 (x, z))
    (hW_x : ∀ y z, W false y z + W true y z = μ_e2 (z, y))
    (hw'_last : ∀ x y,
      (∑ s' : Fin (K + 1) → Bool, if s' (Fin.last K) = x ∧ s' 0 = y then w' s' else 0) =
        ν (x, y)) :
    ∃ w : (Fin (K + 2) → Bool) → ℝ,
      (∀ s, 0 ≤ w s) ∧
      (∀ a b, (∑ s : Fin (K + 2) → Bool,
        if s (Fin.last (K + 1)) = a ∧ s 0 = b then w s else 0) = μ_e2 (a, b)) ∧
      (∀ a b, (∑ s : Fin (K + 2) → Bool,
        if s (Fin.last K).castSucc = a ∧ s (Fin.last (K + 1)) = b then w s else 0) =
          μ_e1 (a, b)) ∧
      (∀ (i : Fin K) (a b : Bool),
        (∑ s : Fin (K + 2) → Bool,
          if s i.castSucc.castSucc = a ∧ s i.succ.castSucc = b then w s else 0) =
        ∑ s' : Fin (K + 1) → Bool, if s' i.castSucc = a ∧ s' i.succ = b then w' s' else 0) := by
  let w : (Fin (K + 2) → Bool) → ℝ := fun s ↦
    let s' : Fin (K + 1) → Bool := fun v ↦ s v.castSucc
    if ν (s' (Fin.last K), s' 0) = 0 then 0
    else w' s' * (W (s' (Fin.last K)) (s' 0) (s (Fin.last (K + 1))) / ν (s' (Fin.last K), s' 0))
  let snocB : (Fin (K + 1) → Bool) → Bool → (Fin (K + 2) → Bool) :=
    @Fin.snoc (K + 1) (fun _ ↦ Bool)
  have hsnoc_sub : ∀ u z (v : Fin (K + 1)), snocB u z v.castSucc = u v :=
    fun u z v ↦ @Fin.snoc_castSucc (K + 1) (fun _ ↦ Bool) z u v
  have hsnoc_last : ∀ u z, snocB u z (Fin.last (K + 1)) = z :=
    fun u z ↦ @Fin.snoc_last (K + 1) (fun _ ↦ Bool) z u
  have hsum_snoc : ∀ g : (Fin (K + 2) → Bool) → ℝ,
      (∑ s : Fin (K + 2) → Bool, g s) = ∑ z : Bool, ∑ s' : Fin (K + 1) → Bool, g (snocB s' z) := by
    intro g
    rw [← Equiv.sum_comp (Fin.snocEquiv fun _ : Fin (K + 2) ↦ Bool), Fintype.sum_prod_type]
    rfl
  have hw_nn : ∀ s, 0 ≤ w s := fun s ↦ by
    dsimp only [w]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (hw'_nn _) (div_nonneg (hW_nn _ _ _) (hν_nn _ _))
  have hsum_z : ∀ s', w (snocB s' false) + w (snocB s' true) = w' s' := by
    intro s'; simp only [w, hsnoc_sub, hsnoc_last]
    by_cases h0 : ν (s' (Fin.last K), s' 0) = 0
    · simp only [h0, ↓reduceIte, add_zero]
      have hsum0 := hw'_last (s' (Fin.last K)) (s' 0); rw [h0] at hsum0
      have hle := Finset.single_le_sum (f := fun u : Fin (K + 1) → Bool ↦
        if u (Fin.last K) = s' (Fin.last K) ∧ u 0 = s' 0 then w' u else 0)
        (fun u _ ↦ by split_ifs; exacts [hw'_nn u, le_rfl]) (Finset.mem_univ s')
      simp only [and_self, ↓reduceIte, hsum0] at hle
      exact (le_antisymm hle (hw'_nn s')).symm
    · simp only [h0, ↓reduceIte]; rw [← mul_add, ← add_div, hW_z, div_self h0, mul_one]
  have hsum_s' : ∀ x y z,
      (∑ s' : Fin (K + 1) → Bool,
        if s' (Fin.last K) = x ∧ s' 0 = y then w (snocB s' z) else 0) = W x y z := by
    intro x y z; simp only [w, hsnoc_sub, hsnoc_last]
    by_cases h0 : ν (x, y) = 0
    · have hlhs : (∑ s' : Fin (K + 1) → Bool,
          if s' (Fin.last K) = x ∧ s' 0 = y then
            if ν (s' (Fin.last K), s' 0) = 0 then 0
            else w' s' * (W (s' (Fin.last K)) (s' 0) z / ν (s' (Fin.last K), s' 0))
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun s' _ ↦ ?_
        by_cases hxy : s' (Fin.last K) = x ∧ s' 0 = y
        · simp [hxy.1, hxy.2, h0]
        · simp [hxy]
      rw [hlhs]; have hz_sum := hW_z x y; rw [h0] at hz_sum
      cases z <;> linarith [hW_nn x y false, hW_nn x y true]
    · trans (∑ s' : Fin (K + 1) → Bool,
          if s' (Fin.last K) = x ∧ s' 0 = y then w' s' else 0) * (W x y z / ν (x, y))
      · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s' _ ↦ ?_
        by_cases hxy : s' (Fin.last K) = x ∧ s' 0 = y
        · simp [hxy.1, hxy.2, h0]
        · simp [hxy]
      · rw [hw'_last, mul_div_cancel₀ _ h0]
  refine ⟨w, hw_nn, fun a b ↦ ?_, fun a b ↦ ?_, fun i a b ↦ ?_⟩
  · rw [hsum_snoc]
    have h0_cast : (0 : Fin (K + 2)) = (0 : Fin (K + 1)).castSucc := rfl
    simp only [hsnoc_last, h0_cast, hsnoc_sub, Fintype.sum_bool]
    have hsp : ∀ z : Bool,
        (∑ s' : Fin (K + 1) → Bool, if z = a ∧ s' 0 = b then w (snocB s' z) else 0) =
          if z = a then W false b z + W true b z else 0 := by
      intro z; split_ifs with hza
      · simp only [hza, true_and, ← hsum_s', ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rcases Bool.dichotomy (s' (Fin.last K)) with hx | hx <;> simp [hx]
      · simp [hza]
    rw [hsp false, hsp true]; cases a <;> simp [hW_x]
  · rw [hsum_snoc]; simp only [hsnoc_sub, hsnoc_last, Fintype.sum_bool]
    have hsp : ∀ z : Bool,
        (∑ s' : Fin (K + 1) → Bool,
          if s' (Fin.last K) = a ∧ z = b then w (snocB s' z) else 0) =
          if z = b then W a false z + W a true z else 0 := by
      intro z; split_ifs with hzb
      · simp only [hzb, and_true, ← hsum_s', ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rcases Bool.dichotomy (s' 0) with hy | hy <;> simp [hy]
      · simp [hzb]
    rw [hsp false, hsp true]; cases b <;> simp [hW_y]
  · rw [hsum_snoc, Finset.sum_comm]; simp only [hsnoc_sub, Fintype.sum_bool]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    split_ifs
    · rw [add_comm]; exact hsum_z s'
    · ring

private lemma exists_three_var_slice {K : ℕ} (hK : 1 ≤ K) {T pK p₀ pLast : ℝ}
    {μ_e1 μ_e2 : Bool × Bool → ℝ} {S : Finset (Fin K) → ℝ}
    (he1_nn : ∀ a b, 0 ≤ μ_e1 (a, b)) (he2_nn : ∀ a b, 0 ≤ μ_e2 (a, b))
    (he1_sum : ∑ p : Bool × Bool, μ_e1 p = T) (he2_sum : ∑ p : Bool × Bool, μ_e2 p = T)
    (hpK : μ_e1 (true, false) + μ_e1 (true, true) = pK)
    (hp0 : μ_e2 (false, true) + μ_e2 (true, true) = p₀)
    (hpL1 : μ_e1 (false, true) + μ_e1 (true, true) = pLast)
    (hpL2 : μ_e2 (true, false) + μ_e2 (true, true) = pLast)
    (hpath_ev : ∀ G₀ : Finset (Fin K), Even G₀.card → |p₀ - pK| ≤ S G₀)
    (hpath_od : ∀ G' : Finset (Fin K), Odd G'.card → |p₀ + pK - T| ≤ S G')
    (hbell_lift : ∀ (G₀ : Finset (Fin K)) (g₁ g₂ : Bool),
      Odd (G₀.card + (if g₁ then 1 else 0) + (if g₂ then 1 else 0)) →
      T ≤ S G₀ + pairBad μ_e1 g₁ + pairBad μ_e2 g₂)
    (hL_U : ∀ G₀ G' : Finset (Fin K), Even G₀.card → Odd G'.card → T ≤ S G₀ + S G') :
    ∃ (θ : ℝ) (W : Bool → Bool → Bool → ℝ),
      (∀ G₀ : Finset (Fin K), Even G₀.card → pK + p₀ - S G₀ ≤ 2 * θ) ∧
      (∀ G' : Finset (Fin K), Odd G'.card → 2 * θ ≤ S G' + pK + p₀ - T) ∧
      (∀ x y z, 0 ≤ W x y z) ∧
      (∀ x y, W x y false + W x y true = mkPairTable T pK p₀ θ (x, y)) ∧
      (∀ x z, W x false z + W x true z = μ_e1 (x, z)) ∧
      (∀ y z, W false y z + W true y z = μ_e2 (z, y)) := by
  let a₁ := μ_e1 (true, true); let a₀ := μ_e1 (true, false)
  let b₁ := μ_e2 (true, true); let b₀ := μ_e2 (false, true)
  have he1_01 : μ_e1 (false, true) = pLast - a₁ := by dsimp [a₁]; linarith
  have he1_00 : μ_e1 (false, false) = T - pLast - a₀ := by
    have := sum_pair_bool μ_e1 ▸ he1_sum; dsimp [a₁, a₀] at *; linarith
  have he2_10 : μ_e2 (true, false) = pLast - b₁ := by dsimp [b₁]; linarith
  have he2_00 : μ_e2 (false, false) = T - pLast - b₀ := by
    have := sum_pair_bool μ_e2 ▸ he2_sum; dsimp [b₁, b₀] at *; linarith
  let l₀ := max 0 (a₀ + b₀ - (T - pLast)); let u₀ := min a₀ b₀
  let l₁ := max 0 (a₁ + b₁ - pLast); let u₁ := min a₁ b₁
  have hl0u0 : l₀ ≤ u₀ := max_le (le_min (he1_nn true false) (he2_nn false true))
    (le_min (by linarith [he2_nn false false]) (by linarith [he1_nn false false]))
  have hl1u1 : l₁ ≤ u₁ := max_le (le_min (he1_nn true true) (he2_nn true true))
    (le_min (by linarith [he2_nn true false]) (by linarith [he1_nn false true]))
  have hFM_U : ∀ G' : Finset (Fin K), Odd G'.card → l₀ + l₁ ≤ (S G' + pK + p₀ - T) / 2 := by
    intro G' hG'
    have hb_tt := hbell_lift G' true true (by obtain ⟨m, hm⟩ := hG'; exact ⟨m + 1, by simp; omega⟩)
    have hb_ff := hbell_lift G' false false (by simpa using hG')
    simp only [pairBad_true, pairBad_false] at hb_tt hb_ff
    have hp_odd := abs_le.mp (hpath_od G' hG')
    rcases max_cases 0 (a₀ + b₀ - (T - pLast)) with ⟨h0, _⟩ | ⟨h0, _⟩ <;>
      rcases max_cases 0 (a₁ + b₁ - pLast) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      dsimp only [l₀, l₁] <;> rw [h0, h1] <;> linarith
  have hL_FM : ∀ G₀ : Finset (Fin K), Even G₀.card → (pK + p₀ - S G₀) / 2 ≤ u₀ + u₁ := by
    intro G₀ hG₀
    have hb_ft := hbell_lift G₀ false true (by obtain ⟨m, hm⟩ := hG₀; exact ⟨m, by simp; omega⟩)
    have hb_tf := hbell_lift G₀ true false (by obtain ⟨m, hm⟩ := hG₀; exact ⟨m, by simp; omega⟩)
    simp only [pairBad_true, pairBad_false] at hb_ft hb_tf
    have hp_ev := abs_le.mp (hpath_ev G₀ hG₀)
    rcases min_cases a₀ b₀ with ⟨h0, _⟩ | ⟨h0, _⟩ <;>
      rcases min_cases a₁ b₁ with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      dsimp only [u₀, u₁] <;> rw [h0, h1] <;> linarith
  let evenSets : Finset (Finset (Fin K)) := Finset.univ.filter fun G₀ ↦ Even G₀.card
  let oddSets : Finset (Finset (Fin K)) := Finset.univ.filter fun G' ↦ Odd G'.card
  have hev_ne : evenSets.Nonempty := ⟨∅, by simp [evenSets]⟩
  have hodd_ne : oddSets.Nonempty := ⟨{⟨0, hK⟩}, by simp [oddSets]⟩
  let fL : Finset (Fin K) → ℝ := fun G₀ ↦ (pK + p₀ - S G₀) / 2
  let fU : Finset (Fin K) → ℝ := fun G' ↦ (S G' + pK + p₀ - T) / 2
  let LBell : ℝ := (evenSets.image fL).max' (hev_ne.image fL)
  let UBell : ℝ := (oddSets.image fU).min' (hodd_ne.image fU)
  have hLB_le_UB : LBell ≤ UBell := Finset.max'_le _ _ _ fun _ hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨G₀, hG₀, rfl⟩
    exact Finset.le_min' _ _ _ fun _ hz ↦ by
      rcases Finset.mem_image.mp hz with ⟨G', hG', rfl⟩
      dsimp [fL, fU]
      linarith [hL_U G₀ G' (Finset.mem_filter.mp hG₀).2 (Finset.mem_filter.mp hG').2]
  have hLB_le_UFM : LBell ≤ u₀ + u₁ := Finset.max'_le _ _ _ fun _ hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨G₀, hG₀, rfl⟩
    exact hL_FM G₀ (Finset.mem_filter.mp hG₀).2
  have hLFM_le_UB : l₀ + l₁ ≤ UBell := Finset.le_min' _ _ _ fun _ hz ↦ by
    rcases Finset.mem_image.mp hz with ⟨G', hG', rfl⟩
    exact hFM_U G' (Finset.mem_filter.mp hG').2
  let θ : ℝ := max (l₀ + l₁) LBell
  have hθ_lo_FM : l₀ + l₁ ≤ θ := le_max_left _ _
  have hθ_hi_FM : θ ≤ u₀ + u₁ := max_le (add_le_add hl0u0 hl1u1) hLB_le_UFM
  have hθ_lo_Bell : LBell ≤ θ := le_max_right _ _
  have hθ_hi_Bell : θ ≤ UBell := max_le hLFM_le_UB hLB_le_UB
  let t₀ : ℝ := min u₀ (θ - l₁); let t₁ : ℝ := θ - t₀
  have ht0_lo : l₀ ≤ t₀ := le_min hl0u0 (by linarith)
  have ht0_hi : t₀ ≤ u₀ := min_le_left _ _
  have ht1_lo : l₁ ≤ t₁ := by dsimp [t₁, t₀]; linarith [min_le_right u₀ (θ - l₁)]
  have ht1_hi : t₁ ≤ u₁ := by
    dsimp [t₁, t₀]; rcases min_cases u₀ (θ - l₁) with ⟨h0, _⟩ | ⟨h0, _⟩ <;> rw [h0] <;> linarith
  refine ⟨θ, fun x y z ↦ if z then mkPairTable pLast a₁ b₁ t₁ (x, y)
      else mkPairTable (T - pLast) a₀ b₀ t₀ (x, y), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G₀ hG₀
    have hev : G₀ ∈ evenSets := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG₀⟩
    have hle : fL G₀ ≤ LBell := Finset.le_max' _ _ (Finset.mem_image_of_mem fL hev)
    dsimp [fL] at hle; linarith
  · intro G' hG'
    have hod : G' ∈ oddSets := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG'⟩
    have hle : UBell ≤ fU G' := Finset.min'_le _ _ (Finset.mem_image_of_mem fU hod)
    dsimp [fU] at hle; linarith
  · intro x y z; cases z
    exacts [mkPairTable_nonneg ht0_lo ht0_hi x y, mkPairTable_nonneg ht1_lo ht1_hi x y]
  · intro x y; cases x <;> cases y <;> simp only [mkPairTable, Bool.false_eq_true, ↓reduceIte] <;>
      dsimp [t₁] <;> linarith
  · intro x z; cases x <;> cases z <;> simp only [mkPairTable, Bool.false_eq_true, ↓reduceIte] <;>
      dsimp [a₀, a₁] at * <;> linarith
  · intro y z; cases y <;> cases z <;> simp only [mkPairTable, Bool.false_eq_true, ↓reduceIte] <;>
      dsimp [b₀, b₁] at * <;> linarith

/-- Inductive nonnegative cycle gluing on `Fin M` (`M ≥ 2`): marginally consistent nonnegative
`2 × 2` edge tables of total mass `T` satisfying all odd-subset Bell inequalities admit a global
nonnegative coupling `w : (Fin M → Bool) → ℝ` matching all cyclic edge marginals. -/
theorem cycle_gluing :
    ∀ {M : ℕ} (hM : 2 ≤ M) {T : ℝ} (μ : Fin M → Bool × Bool → ℝ),
      (∀ k a b, 0 ≤ μ k (a, b)) →
      (∀ k, ∑ p : Bool × Bool, μ k p = T) →
      (∀ (k : Fin M) (b : Bool),
        μ k (false, b) + μ k (true, b) =
          μ ⟨(k.val + 1) % M, Nat.mod_lt _ (by omega)⟩ (b, false) +
            μ ⟨(k.val + 1) % M, Nat.mod_lt _ (by omega)⟩ (b, true)) →
      (∀ G : Finset (Fin M), Odd G.card →
        T ≤ ∑ k : Fin M, ∑ p : Bool × Bool,
          if Bool.xor p.1 p.2 ≠ decide (k ∈ G) then μ k p else 0) →
      ∃ w : (Fin M → Bool) → ℝ,
        (∀ s, 0 ≤ w s) ∧
        ∀ (k : Fin M) (a b : Bool),
          (∑ s : Fin M → Bool,
            if s k = a ∧ s ⟨(k.val + 1) % M, Nat.mod_lt _ (by omega)⟩ = b then w s else 0) =
            μ k (a, b) := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base =>
    intro T μ hnn hsum hmarg hbell
    exact cycle_gluing_two μ hnn hsum hmarg hbell
  | succ M hM ih =>
    obtain ⟨K, hK, rfl⟩ : ∃ K, 1 ≤ K ∧ M = K + 1 := ⟨M - 1, by omega, by omega⟩
    intro T μ hnn hsum hmarg hbell
    let e₁ : Fin (K + 2) := (Fin.last K).castSucc
    let e₂ : Fin (K + 2) := Fin.last (K + 1)
    let p : Fin (K + 1) → ℝ := fun v ↦ μ v.castSucc (true, false) + μ v.castSucc (true, true)
    let p₀ : ℝ := p 0; let pK : ℝ := p (Fin.last K)
    let pLast : ℝ := μ e₁ (false, true) + μ e₁ (true, true)
    have hpLast_eq : μ e₂ (true, false) + μ e₂ (true, true) = pLast := by
      have hm := hmarg e₁ true
      have hmod : (⟨(e₁.val + 1) % (K + 2), Nat.mod_lt _ (by omega)⟩ : Fin (K + 2)) = e₂ := by
        ext; simp [e₁, e₂, Nat.mod_eq_of_lt (by omega : K + 1 < K + 2)]
      rw [hmod] at hm; exact hm.symm
    have hp0_eq : μ e₂ (false, true) + μ e₂ (true, true) = p₀ := by
      have hm := hmarg e₂ true
      have hmod : (⟨(e₂.val + 1) % (K + 2), Nat.mod_lt _ (by omega)⟩ : Fin (K + 2)) = 0 := by
        ext; simp [e₂]
      rwa [hmod] at hm
    have hchain_snd : ∀ i : Fin K,
        μ i.castSucc.castSucc (false, true) + μ i.castSucc.castSucc (true, true) = p i.succ := by
      intro i; have hm := hmarg i.castSucc.castSucc true
      have hmod : (⟨(i.castSucc.castSucc.val + 1) % (K + 2), Nat.mod_lt _ (by omega)⟩ :
          Fin (K + 2)) = i.succ.castSucc := by
        ext; simp only [Fin.val_castSucc, Fin.val_succ]; exact Nat.mod_eq_of_lt (by omega)
      rwa [hmod] at hm
    let S : Finset (Fin K) → ℝ := fun G₀ ↦
      ∑ i : Fin K, pairBad (μ i.castSucc.castSucc) (decide (i ∈ G₀))
    have hpath := fun G₀ ↦ chain_parity_bound K T p (fun i ↦ μ i.castSucc.castSucc)
      (fun i a b ↦ hnn i.castSucc.castSucc a b) (fun i ↦ hsum i.castSucc.castSucc)
      (fun _ ↦ rfl) hchain_snd G₀
    have hbell_lift : ∀ (G₀ : Finset (Fin K)) (g₁ g₂ : Bool),
        Odd (G₀.card + (if g₁ then 1 else 0) + (if g₂ then 1 else 0)) →
        T ≤ S G₀ + pairBad (μ e₁) g₁ + pairBad (μ e₂) g₂ := by
      intro G₀ g₁ g₂ hodd
      let inLift : Fin (K + 2) → Bool :=
        Fin.lastCases g₂ (Fin.lastCases g₁ fun i : Fin K ↦ decide (i ∈ G₀))
      let G : Finset (Fin (K + 2)) := Finset.univ.filter fun x ↦ inLift x = true
      have hcardG : G.card = G₀.card + (if g₁ then 1 else 0) + (if g₂ then 1 else 0) := by
        rw [Finset.card_filter, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; simp [inLift]
      have hb := hbell G (hcardG ▸ hodd)
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hb
      change T ≤ (∑ i : Fin K, pairBad (μ i.castSucc.castSucc) (decide (_ ∈ G))) +
        pairBad (μ e₁) (decide (e₁ ∈ G)) + pairBad (μ e₂) (decide (e₂ ∈ G)) at hb
      simpa only [show ∀ x, decide (x ∈ G) = inLift x from fun x ↦ by simp [G],
        inLift, e₁, e₂, Fin.lastCases_last, Fin.lastCases_castSucc] using hb
    have hL_U : ∀ G₀ G' : Finset (Fin K), Even G₀.card → Odd G'.card → T ≤ S G₀ + S G' := by
      intro G₀ G' hG₀ hG'
      have hne : G₀ ≠ G' := by
        intro heq; subst heq; obtain ⟨m₁, hm₁⟩ := hG₀; obtain ⟨m₂, hm₂⟩ := hG'; omega
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin K, decide (i₀ ∈ G₀) ≠ decide (i₀ ∈ G') := by
        by_contra hall; push Not at hall
        exact hne (Finset.ext fun i ↦ decide_eq_decide.mp (hall i))
      have hi₀_sum : pairBad (μ i₀.castSucc.castSucc) (decide (i₀ ∈ G₀)) +
          pairBad (μ i₀.castSucc.castSucc) (decide (i₀ ∈ G')) = T := by
        rcases Bool.dichotomy (decide (i₀ ∈ G₀)) with h1 | h1 <;>
          rcases Bool.dichotomy (decide (i₀ ∈ G')) with h2 | h2
        · exact (hi₀ (h1.trans h2.symm)).elim
        · rw [h1, h2, pairBad_false, pairBad_true]
          linarith [sum_pair_bool (μ i₀.castSucc.castSucc) ▸ hsum i₀.castSucc.castSucc]
        · rw [h1, h2, pairBad_true, pairBad_false]
          linarith [sum_pair_bool (μ i₀.castSucc.castSucc) ▸ hsum i₀.castSucc.castSucc]
        · exact (hi₀ (h1.trans h2.symm)).elim
      dsimp [S]; rw [← Finset.sum_add_distrib, ← hi₀_sum]
      refine Finset.single_le_sum
        (f := fun i : Fin K ↦ pairBad (μ i.castSucc.castSucc) (decide (i ∈ G₀)) +
          pairBad (μ i.castSucc.castSucc) (decide (i ∈ G')))
        (fun i _ ↦ ?_) (Finset.mem_univ i₀)
      have hpb : ∀ b, 0 ≤ pairBad (μ i.castSucc.castSucc) b := by
        rintro (_ | _)
        · rw [pairBad_false]; linarith [hnn i.castSucc.castSucc false true,
            hnn i.castSucc.castSucc true false]
        · rw [pairBad_true]; linarith [hnn i.castSucc.castSucc false false,
            hnn i.castSucc.castSucc true true]
      exact add_nonneg (hpb _) (hpb _)
    obtain ⟨θ, W, hθ_ev, hθ_od, hW_nn, hW_sum_z, hW_sum_y, hW_sum_x⟩ :=
      exists_three_var_slice hK (hnn e₁) (hnn e₂) (hsum e₁) (hsum e₂) rfl hp0_eq rfl hpLast_eq
        (fun G₀ hG₀ ↦ (hpath G₀).1 hG₀) (fun G' hG' ↦ (hpath G').2 hG') hbell_lift hL_U
    let ν : Bool × Bool → ℝ := mkPairTable T pK p₀ θ
    have hν_nn : ∀ a b, 0 ≤ ν (a, b) := fun a b ↦ by
      dsimp [ν]; rw [← hW_sum_z a b]; exact add_nonneg (hW_nn a b false) (hW_nn a b true)
    let μ' : Fin (K + 1) → Bool × Bool → ℝ :=
      Fin.lastCases ν fun i : Fin K ↦ μ i.castSucc.castSucc
    have hμ'_nn : ∀ v a b, 0 ≤ μ' v (a, b) :=
      Fin.lastCases (by simpa [μ'] using hν_nn)
        fun i a b ↦ by simpa [μ'] using hnn i.castSucc.castSucc a b
    have hμ'_sum : ∀ v, ∑ x : Bool × Bool, μ' v x = T :=
      Fin.lastCases (by simp only [μ', Fin.lastCases_last, ν, sum_pair_bool, mkPairTable]; ring)
        fun i ↦ by simpa [μ'] using hsum i.castSucc.castSucc
    have hμ'_fst : ∀ v : Fin (K + 1), μ' v (true, false) + μ' v (true, true) = p v :=
      Fin.lastCases (by simp [μ', ν, mkPairTable, pK]) fun i ↦ by simp [μ', p]
    have hμ'_snd : ∀ v : Fin (K + 1),
        μ' v (false, true) + μ' v (true, true) =
          p ⟨(v.val + 1) % (K + 1), Nat.mod_lt _ (by omega)⟩ := by
      refine Fin.lastCases ?_ fun i ↦ ?_
      · have hmod : (⟨((Fin.last K).val + 1) % (K + 1), Nat.mod_lt _ (by omega)⟩ :
            Fin (K + 1)) = 0 := by ext; simp
        rw [hmod]; simp [μ', ν, mkPairTable, p₀]
      · have hmod : (⟨(i.castSucc.val + 1) % (K + 1), Nat.mod_lt _ (by omega)⟩ :
            Fin (K + 1)) = i.succ := by
          ext; simp only [Fin.val_castSucc, Fin.val_succ]; exact Nat.mod_eq_of_lt (by omega)
        rw [hmod]; simpa [μ'] using hchain_snd i
    have hμ'_marg : ∀ (v : Fin (K + 1)) (b : Bool),
        μ' v (false, b) + μ' v (true, b) =
          μ' ⟨(v.val + 1) % (K + 1), Nat.mod_lt _ (by omega)⟩ (b, false) +
            μ' ⟨(v.val + 1) % (K + 1), Nat.mod_lt _ (by omega)⟩ (b, true) := by
      intro v b
      set v' : Fin (K + 1) := ⟨(v.val + 1) % (K + 1), Nat.mod_lt _ (by omega)⟩
      cases b
      · linarith [sum_pair_bool (μ' v) ▸ hμ'_sum v,
          sum_pair_bool (μ' v') ▸ hμ'_sum v', hμ'_snd v, hμ'_fst v']
      · linarith [hμ'_snd v, hμ'_fst v']
    have hμ'_bell : ∀ H : Finset (Fin (K + 1)), Odd H.card →
        T ≤ ∑ v : Fin (K + 1), ∑ x : Bool × Bool,
          if Bool.xor x.1 x.2 ≠ decide (v ∈ H) then μ' v x else 0 := by
      intro H hH
      let H₀ : Finset (Fin K) := Finset.univ.filter fun i : Fin K ↦ i.castSucc ∈ H
      have hcardH : H.card = H₀.card + if Fin.last K ∈ H then 1 else 0 := card_fin_succ_split H
      rw [Fin.sum_univ_castSucc]
      change T ≤ (∑ i : Fin K, pairBad (μ' i.castSucc) (decide (i.castSucc ∈ H))) +
        pairBad (μ' (Fin.last K)) (decide (Fin.last K ∈ H))
      simp only [μ', Fin.lastCases_last, Fin.lastCases_castSucc,
        show ∀ i : Fin K, decide (i.castSucc ∈ H) = decide (i ∈ H₀) from fun i ↦ by simp [H₀]]
      change T ≤ S H₀ + pairBad ν (decide (Fin.last K ∈ H))
      by_cases hl : Fin.last K ∈ H
      · simp only [hl, ↓reduceIte, decide_true, pairBad_true, ν, mkPairTable] at hcardH ⊢
        have hev : Even H₀.card := by rw [Nat.odd_iff] at hH; rw [Nat.even_iff]; omega
        linarith [hθ_ev H₀ hev]
      · simp only [hl, ↓reduceIte, add_zero, decide_false, pairBad_false, ν, mkPairTable]
          at hcardH ⊢
        linarith [hθ_od H₀ (hcardH ▸ hH)]
    obtain ⟨w', hw'_nn, hw'_edge⟩ := ih μ' hμ'_nn hμ'_sum hμ'_marg hμ'_bell
    have hw'_last : ∀ x y : Bool,
        (∑ s' : Fin (K + 1) → Bool, if s' (Fin.last K) = x ∧ s' 0 = y then w' s' else 0) =
          ν (x, y) := by
      intro x y; have h := hw'_edge (Fin.last K) x y
      have hmod : (⟨((Fin.last K).val + 1) % (K + 1), Nat.mod_lt _ (by omega)⟩ :
          Fin (K + 1)) = 0 := by ext; simp
      simpa [hmod, μ'] using h
    obtain ⟨w, hw_nn, hw_e2, hw_e1, hw_pre⟩ :=
      fiber_glue_step hw'_nn hW_nn hν_nn hW_sum_z hW_sum_y hW_sum_x hw'_last
    refine ⟨w, hw_nn, Fin.lastCases ?_ (Fin.lastCases ?_ fun i a b ↦ ?_)⟩
    · intro a b
      have hmod : (⟨((Fin.last (K + 1)).val + 1) % (K + 2), Nat.mod_lt _ (by omega)⟩ :
          Fin (K + 2)) = 0 := by ext; simp
      rw [hmod]; exact hw_e2 a b
    · intro a b
      have hmod : (⟨((Fin.last K).castSucc.val + 1) % (K + 2), Nat.mod_lt _ (by omega)⟩ :
          Fin (K + 2)) = Fin.last (K + 1) := by
        ext; simp [Nat.mod_eq_of_lt (by omega : K + 1 < K + 2)]
      rw [hmod]; exact hw_e1 a b
    · have hmod : (⟨(i.castSucc.castSucc.val + 1) % (K + 2), Nat.mod_lt _ (by omega)⟩ :
          Fin (K + 2)) = i.succ.castSucc := by
        ext; simp only [Fin.val_castSucc, Fin.val_succ]; exact Nat.mod_eq_of_lt (by omega)
      have hmod' : (⟨(i.castSucc.val + 1) % (K + 1), Nat.mod_lt _ (by omega)⟩ :
          Fin (K + 1)) = i.succ := by
        ext; simp only [Fin.val_castSucc, Fin.val_succ]; exact Nat.mod_eq_of_lt (by omega)
      have he := hw'_edge i.castSucc a b
      rw [hmod'] at he
      rw [hmod, hw_pre i a b]
      simpa [μ'] using he

end CycleGluing

end Papers.arxiv_2305_16574
