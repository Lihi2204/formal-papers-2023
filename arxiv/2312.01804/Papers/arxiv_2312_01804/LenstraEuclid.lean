module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Chiarelli, Clément Dallard, Andreas
   Darmann, Stefan Lendl, Martin Milanič, Peter Muršič, Ulrich Pferschy, "Minimizing Maximum
   Dissatisfaction in the Allocation of Indivisible Items under a Common Preference Graph",
   arXiv:2312.01804, https://arxiv.org/abs/2312.01804. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01804.LenstraLinAlg
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extended-Euclidean Unimodular Matrix Completion

This module implements a fuel-bounded nonnegative extended Euclidean algorithm (`euclid2Nat`,
`euclid2Int`) with exact polynomial bit-length invariants at every iteration, and lifts it to
`euclidUnimodular`: given any nonzero `h ∈ ℤ^p`, computes `U, Uinv ∈ GL_p(ℤ)` and `g ≠ 0` such
that `U * Uinv = Uinv * U = I`, `hᵀ U = (0, ..., 0, g)`, and every entry of `U, Uinv` has
absolute value at most `(2 * H)^(p - 1)`.
-/

namespace Papers.arxiv_2312_01804

public section

/-- State of the nonnegative extended Euclidean algorithm: `(r0, r1, s0, s1, t0, t1, par)`. -/
abbrev EuclidNatState := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Bool

/-- One step of the nonnegative extended Euclidean algorithm. -/
@[expose]
def euclid2NatStep (st : EuclidNatState) (_ : ℕ) : EuclidNatState :=
  let (r0, r1, s0, s1, t0, t1, par) := st
  if r1 == 0 then st
  else
    let q := r0 / r1
    let r2 := r0 % r1
    (r1, r2, s1, s0 + q * s1, t1, t0 + q * t1, !par)

/-- Fuel-bounded extended Euclidean algorithm on `a b : ℕ`, returning `(g, s, t, u, v)` with
`s * a + t * b = g`, `u * a + v * b = 0`, and `s * v - t * u = 1`. -/
@[expose]
def euclid2Nat (a b : ℕ) : ℕ × ℤ × ℤ × ℤ × ℤ :=
  let fuel := a.size + b.size + 2
  let (r0, _, s0, s1, t0, t1, par) :=
    (List.range fuel).foldl euclid2NatStep (a, b, 1, 0, 0, 1, false)
  let sgn : ℤ := if par then -1 else 1
  (r0, sgn * (s0 : ℤ), -(sgn * (t0 : ℤ)), -(s1 : ℤ), (t1 : ℤ))

/-- Signed extended Euclidean algorithm on `a b : ℤ`, returning `(g, s, t, u, v)` with
`s * a + t * b = g`, `u * a + v * b = 0`, `s * v - t * u = 1`, and `g > 0` whenever
`a ≠ 0 ∨ b ≠ 0`. -/
@[expose]
def euclid2Int (a b : ℤ) : ℤ × ℤ × ℤ × ℤ × ℤ :=
  let (g, s0, t0, u0, v0) := euclid2Nat a.natAbs b.natAbs
  let sa : ℤ := if a < 0 then -1 else 1
  let sb : ℤ := if b < 0 then -1 else 1
  ((g : ℤ), sa * s0, sb * t0, sb * u0, sa * v0)

/-- State of the unimodular vector-reduction sweep: `(curVec, U, Uinv)`. -/
abbrev UnimodState := List ℤ × List (List ℤ) × List (List ℤ)

/-- One sweep step `i < p - 1` reducing entry `i` of `cur` against entry `p - 1` via a `2 × 2`
unimodular operation on columns `(p - 1, i)` of `U` and rows `(p - 1, i)` of `Uinv`. -/
@[expose]
def euclidUnimodularStep (p : ℕ) (st : UnimodState) (i : ℕ) : UnimodState :=
  let (cur, U, Uinv) := st
  let a := cur.getD (p - 1) 0
  let b := cur.getD i 0
  if a == 0 && b == 0 then st
  else
    let (g, s, t, u, v) := euclid2Int a b
    let cur' := (List.range p).map fun j =>
      if j == p - 1 then g
      else if j == i then 0
      else cur.getD j 0
    let U' := (List.range p).map fun r =>
      let row := U.getD r []
      let up := row.getD (p - 1) 0
      let ui := row.getD i 0
      (List.range p).map fun c =>
        if c == p - 1 then s * up + t * ui
        else if c == i then u * up + v * ui
        else row.getD c 0
    let rowP := Uinv.getD (p - 1) []
    let rowI := Uinv.getD i []
    let Uinv' := (List.range p).map fun r =>
      if r == p - 1 then
        (List.range p).map fun c => v * rowP.getD c 0 - u * rowI.getD c 0
      else if r == i then
        (List.range p).map fun c => -t * rowP.getD c 0 + s * rowI.getD c 0
      else
        (List.range p).map fun c => (Uinv.getD r []).getD c 0
    (cur', U', Uinv')

theorem euclidUnimodularStep_eq (p : ℕ) (st : UnimodState) (i : ℕ) :
    euclidUnimodularStep p st i =
      (let (cur, U, Uinv) := st
      let a := cur.getD (p - 1) 0
      let b := cur.getD i 0
      if a == 0 && b == 0 then st
      else
        let (g, s, t, u, v) := euclid2Int a b
        let cur' := (List.range p).map fun j =>
          if j == p - 1 then g
          else if j == i then 0
          else cur.getD j 0
        let U' := (List.range p).map fun r =>
          let row := U.getD r []
          let up := row.getD (p - 1) 0
          let ui := row.getD i 0
          (List.range p).map fun c =>
            if c == p - 1 then s * up + t * ui
            else if c == i then u * up + v * ui
            else row.getD c 0
        let rowP := Uinv.getD (p - 1) []
        let rowI := Uinv.getD i []
        let Uinv' := (List.range p).map fun r =>
          if r == p - 1 then
            (List.range p).map fun c => v * rowP.getD c 0 - u * rowI.getD c 0
          else if r == i then
            (List.range p).map fun c => -t * rowP.getD c 0 + s * rowI.getD c 0
          else
            (List.range p).map fun c => (Uinv.getD r []).getD c 0
        (cur', U', Uinv')) := rfl

/-- Given a vector `h` of length `p ≥ 1`, compute `(U, Uinv, g)` where `U, Uinv ∈ GL_p(ℤ)` are
mutually inverse integer matrices and `hᵀ * U = (0, ..., 0, g)`. -/
@[expose]
def euclidUnimodular (p : ℕ) (h : List ℤ) : List (List ℤ) × List (List ℤ) × ℤ :=
  let cur0 := (List.range p).map fun j => h.getD j 0
  let idMat := (List.range p).map fun r =>
    (List.range p).map fun c => if r == c then (1 : ℤ) else 0
  let (cur, U, Uinv) := (List.range (p - 1)).foldl (euclidUnimodularStep p) (cur0, idMat, idMat)
  (U, Uinv, cur.getD (p - 1) 0)

/-! ### Invariants and Exactness of `euclid2Nat` and `euclid2Int` -/

private def euclidNatInv (a b : ℕ) (st : EuclidNatState) : Prop :=
  let (r0, r1, s0, s1, t0, t1, par) := st
  let sgn : ℤ := if par then -1 else 1
  (r0 : ℤ) = sgn * ((s0 : ℤ) * (a : ℤ) - (t0 : ℤ) * (b : ℤ)) ∧
  (r1 : ℤ) = -sgn * ((s1 : ℤ) * (a : ℤ) - (t1 : ℤ) * (b : ℤ)) ∧
  (s0 : ℤ) * (t1 : ℤ) - (t0 : ℤ) * (s1 : ℤ) = sgn ∧
  t1 * r0 + t0 * r1 = a ∧
  s1 * r0 + s0 * r1 = b ∧
  r0 ≤ max a b ∧ r1 ≤ max a b ∧
  s0 ≤ max 1 b ∧ s1 ≤ max 1 b ∧
  t0 ≤ max 1 a ∧ t1 ≤ max 1 a ∧
  (a ≠ 0 ∨ b ≠ 0 → 0 < r0 ∨ 0 < r1) ∧
  (r1 = 0 → a ≠ 0 ∨ b ≠ 0 → 0 < r0)

private lemma euclidNatInv_init (a b : ℕ) : euclidNatInv a b (a, b, 1, 0, 0, 1, false) := by
  dsimp only [euclidNatInv]
  refine ⟨by simp, by simp, by simp, by ring, by ring,
    le_max_left _ _, le_max_right _ _, le_max_left _ _, Nat.zero_le _,
    Nat.zero_le _, le_max_left _ _, fun h => ?_, fun hb h => ?_⟩
  · rcases h with ha | hb
    · exact Or.inl (Nat.pos_of_ne_zero ha)
    · exact Or.inr (Nat.pos_of_ne_zero hb)
  · rcases h with ha | hb'
    · exact Nat.pos_of_ne_zero ha
    · exact absurd hb hb'

private lemma euclidNatInv_step {a b : ℕ} {st : EuclidNatState} (hinv : euclidNatInv a b st)
    (idx : ℕ) : euclidNatInv a b (euclid2NatStep st idx) := by
  rcases st with ⟨r0, r1, s0, s1, t0, t1, par⟩
  dsimp only [euclid2NatStep]
  by_cases hr1 : r1 = 0
  · have hb : (r1 == 0) = true := beq_iff_eq.mpr hr1
    simp only [hb, ↓reduceIte]; exact hinv
  · simp only [beq_eq_false_iff_ne.mpr hr1, Bool.false_eq_true, ↓reduceIte]
    dsimp only [euclidNatInv] at hinv ⊢
    obtain ⟨h1, h2, hdet, hta, hsb, hr0_le, hr1_le, hs0_le, hs1_le, ht0_le, ht1_le, _, _⟩ := hinv
    set q := r0 / r1
    set r2 := r0 % r1
    have hdiv : q * r1 + r2 = r0 := by
      have := Nat.div_add_mod r0 r1; rw [mul_comm] at this; exact this
    have hdivZ : (q : ℤ) * (r1 : ℤ) + (r2 : ℤ) = (r0 : ℤ) := by exact_mod_cast hdiv
    have hsgn_not : (if (!par) = true then (-1 : ℤ) else 1) =
        -(if par = true then (-1 : ℤ) else 1) := by cases par <;> simp
    have hta' : (t0 + q * t1) * r1 + t1 * r2 = a := by
      calc (t0 + q * t1) * r1 + t1 * r2 = t1 * (q * r1 + r2) + t0 * r1 := by ring
        _ = t1 * r0 + t0 * r1 := by rw [hdiv]
        _ = a := hta
    have hsb' : (s0 + q * s1) * r1 + s1 * r2 = b := by
      calc (s0 + q * s1) * r1 + s1 * r2 = s1 * (q * r1 + r2) + s0 * r1 := by ring
        _ = s1 * r0 + s0 * r1 := by rw [hdiv]
        _ = b := hsb
    have hr1_pos : 1 ≤ r1 := Nat.pos_of_ne_zero hr1
    have hs1'_le : s0 + q * s1 ≤ max 1 b := by
      have hle : s0 + q * s1 ≤ (s0 + q * s1) * r1 := Nat.le_mul_of_pos_right _ hr1_pos
      have hle2 : (s0 + q * s1) * r1 ≤ b := by omega
      exact le_trans (le_trans hle hle2) (le_max_right 1 b)
    have ht1'_le : t0 + q * t1 ≤ max 1 a := by
      have hle : t0 + q * t1 ≤ (t0 + q * t1) * r1 := Nat.le_mul_of_pos_right _ hr1_pos
      have hle2 : (t0 + q * t1) * r1 ≤ a := by omega
      exact le_trans (le_trans hle hle2) (le_max_right 1 a)
    have hr2_le : r2 ≤ max a b := le_trans (le_of_lt (Nat.mod_lt r0 hr1_pos)) hr1_le
    refine ⟨?_, ?_, ?_, hta', hsb', hr1_le, hr2_le, hs1_le, hs1'_le, ht1_le, ht1'_le,
      fun _ => Or.inl hr1_pos, fun _ _ => hr1_pos⟩
    · rw [hsgn_not]; exact h2
    · rw [hsgn_not, neg_neg]
      have : (r2 : ℤ) = (r0 : ℤ) - (q : ℤ) * (r1 : ℤ) := by linarith
      rw [this, h1, h2]; push_cast; ring
    · rw [hsgn_not]; push_cast; linarith

/-- Every prefix of the `euclid2Nat` fold satisfies all invariants and entry bounds. -/
theorem euclid2Nat_fold_bound (a b k : ℕ) :
    let st := (List.range k).foldl euclid2NatStep (a, b, 1, 0, 0, 1, false)
    st.1 ≤ max a b ∧ st.2.1 ≤ max a b ∧
    st.2.2.1 ≤ max 1 b ∧ st.2.2.2.1 ≤ max 1 b ∧
    st.2.2.2.2.1 ≤ max 1 a ∧ st.2.2.2.2.2.1 ≤ max 1 a := by
  have hinv : euclidNatInv a b ((List.range k).foldl euclid2NatStep (a, b, 1, 0, 0, 1, false)) := by
    induction k with
    | zero => exact euclidNatInv_init a b
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact euclidNatInv_step ih k
  rcases hst : (List.range k).foldl euclid2NatStep (a, b, 1, 0, 0, 1, false) with
    ⟨r0, r1, s0, s1, t0, t1, par⟩
  rw [hst] at hinv
  dsimp only [euclidNatInv] at hinv
  exact ⟨hinv.2.2.2.2.2.1, hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.1,
    hinv.2.2.2.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.1⟩

private lemma two_mul_mod_lt {r0 r1 : ℕ} (hr1 : 0 < r1) (hle : r1 ≤ r0) :
    2 * (r0 % r1) < r0 := by
  by_cases hhalf : 2 * r1 ≤ r0
  · have := Nat.mod_lt r0 hr1; omega
  · have hq : r0 / r1 = 1 := by
      have h1 : 1 ≤ r0 / r1 := Nat.div_pos hle hr1
      have h2 : r0 / r1 < 2 := Nat.div_lt_of_lt_mul (by omega)
      omega
    have hdm := Nat.div_add_mod r0 r1
    rw [hq, mul_one] at hdm
    omega

/-- Exact specification of `euclid2Nat`. -/
theorem euclid2Nat_spec (a b : ℕ) :
    let (g, s, t, u, v) := euclid2Nat a b
    s * (a : ℤ) + t * (b : ℤ) = (g : ℤ) ∧
    u * (a : ℤ) + v * (b : ℤ) = 0 ∧
    s * v - t * u = 1 ∧
    g ≤ max a b ∧ (a ≠ 0 ∨ b ≠ 0 → 0 < g) ∧
    s.natAbs ≤ max 1 b ∧ u.natAbs ≤ max 1 b ∧
    t.natAbs ≤ max 1 a ∧ v.natAbs ≤ max 1 a := by
  set fuel := a.size + b.size + 2
  have hinv_k : ∀ k, euclidNatInv a b
      ((List.range k).foldl euclid2NatStep (a, b, 1, 0, 0, 1, false)) := by
    intro k
    induction k with
    | zero => exact euclidNatInv_init a b
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact euclidNatInv_step ih k
  -- After 1 step, `r1 ≤ r0`, and every subsequent step halves `r0 * r1` while `r1 > 0`.
  have hprod_dec : ∀ k,
      let st := (List.range (k + 1)).foldl euclid2NatStep (a, b, 1, 0, 0, 1, false)
      st.2.1 ≤ st.1 ∧ 2 ^ k * (st.1 * st.2.1) ≤ a * b := by
    intro k
    induction k with
    | zero =>
      simp only [zero_add, List.range_one, List.foldl_cons, List.foldl_nil, euclid2NatStep]
      by_cases hb : b = 0
      · simp [hb]
      · simp only [beq_eq_false_iff_ne.mpr hb, Bool.false_eq_true, ↓reduceIte, pow_zero, one_mul]
        have hlt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
        refine ⟨le_of_lt hlt, ?_⟩
        calc b * (a % b) ≤ b * a := Nat.mul_le_mul_left b (Nat.mod_le a b)
          _ = a * b := mul_comm b a
    | succ k ih =>
      dsimp only at ih ⊢
      rw [List.range_succ (n := k + 1), List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := (List.range (k + 1)).foldl euclid2NatStep (a, b, 1, 0, 0, 1, false)
      rcases st with ⟨r0, r1, s0, s1, t0, t1, par⟩
      dsimp only [euclid2NatStep] at ih ⊢
      by_cases hr1 : r1 = 0
      · simp [hr1]
      · simp only [beq_eq_false_iff_ne.mpr hr1, Bool.false_eq_true, ↓reduceIte]
        have hr1_pos : 0 < r1 := Nat.pos_of_ne_zero hr1
        have hlt : r0 % r1 < r1 := Nat.mod_lt r0 hr1_pos
        refine ⟨le_of_lt hlt, ?_⟩
        have h2 : 2 * (r1 * (r0 % r1)) ≤ r0 * r1 := by
          have := two_mul_mod_lt hr1_pos ih.1
          calc 2 * (r1 * (r0 % r1)) = r1 * (2 * (r0 % r1)) := by ring
            _ ≤ r1 * r0 := Nat.mul_le_mul_left r1 (le_of_lt this)
            _ = r0 * r1 := mul_comm r1 r0
        calc 2 ^ (k + 1) * (r1 * (r0 % r1))
            = 2 ^ k * (2 * (r1 * (r0 % r1))) := by rw [pow_succ]; ring
          _ ≤ 2 ^ k * (r0 * r1) := Nat.mul_le_mul_left _ h2
          _ ≤ a * b := ih.2
  have hterm : ((List.range fuel).foldl euclid2NatStep (a, b, 1, 0, 0, 1, false)).2.1 = 0 := by
    have hpd := hprod_dec (a.size + b.size + 1)
    have hfuel_eq : a.size + b.size + 1 + 1 = fuel := by omega
    rw [hfuel_eq] at hpd
    set stF := (List.range fuel).foldl euclid2NatStep (a, b, 1, 0, 0, 1, false)
    have hpow_gt : a * b < 2 ^ (a.size + b.size) := by
      have ha : a < 2 ^ a.size := Nat.lt_size_self a
      have hb : b < 2 ^ b.size := Nat.lt_size_self b
      rw [pow_add]
      exact Nat.mul_lt_mul'' ha hb
    have hst_zero : stF.1 * stF.2.1 = 0 := by
      have h1 : 2 ^ (a.size + b.size) ≤ 2 ^ (a.size + b.size + 1) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
      have h2 : 2 ^ (a.size + b.size + 1) * (stF.1 * stF.2.1) ≤ a * b := hpd.2
      by_contra hne
      have hpos : 1 ≤ stF.1 * stF.2.1 := Nat.pos_of_ne_zero hne
      have h3 : 2 ^ (a.size + b.size + 1) ≤ 2 ^ (a.size + b.size + 1) * (stF.1 * stF.2.1) :=
        Nat.le_mul_of_pos_right _ hpos
      omega
    rcases mul_eq_zero.mp hst_zero with hr0 | hr1
    · have : stF.2.1 ≤ stF.1 := hpd.1; omega
    · exact hr1
  have hinv := hinv_k fuel
  dsimp only [euclid2Nat]
  rcases hst : (List.range fuel).foldl euclid2NatStep (a, b, 1, 0, 0, 1, false) with
    ⟨r0, r1, s0, s1, t0, t1, par⟩
  rw [hst] at hinv hterm
  dsimp only at hterm
  subst hterm
  dsimp only [euclidNatInv] at hinv
  obtain ⟨h1, h2, hdet, _, _, hr0_le, _, hs0_le, hs1_le, ht0_le, ht1_le, _, hr0_pos⟩ := hinv
  have hsgn_sq : (if par = true then (-1 : ℤ) else 1) *
      (if par = true then (-1 : ℤ) else 1) = 1 := by cases par <;> simp
  have hsgn_abs : (if par = true then (-1 : ℤ) else 1).natAbs = 1 := by cases par <;> simp
  refine ⟨?_, ?_, ?_, hr0_le, hr0_pos rfl, ?_, ?_, ?_, ?_⟩
  · linarith
  · have h2' : (s1 : ℤ) * (a : ℤ) - (t1 : ℤ) * (b : ℤ) = 0 := by
      cases par <;> simp at h2 <;> linarith
    linarith
  · calc (if par = true then (-1 : ℤ) else 1) * (s0 : ℤ) * (t1 : ℤ) -
          -((if par = true then (-1 : ℤ) else 1) * (t0 : ℤ)) * -(s1 : ℤ)
        = (if par = true then (-1 : ℤ) else 1) *
            ((s0 : ℤ) * (t1 : ℤ) - (t0 : ℤ) * (s1 : ℤ)) := by ring
      _ = (if par = true then (-1 : ℤ) else 1) *
            (if par = true then (-1 : ℤ) else 1) := by rw [hdet]
      _ = 1 := hsgn_sq
  · rw [Int.natAbs_mul, hsgn_abs, one_mul, Int.natAbs_natCast]; exact hs0_le
  · rw [Int.natAbs_neg, Int.natAbs_natCast]; exact hs1_le
  · rw [Int.natAbs_neg, Int.natAbs_mul, hsgn_abs, one_mul, Int.natAbs_natCast]; exact ht0_le
  · rw [Int.natAbs_natCast]; exact ht1_le

/-- Exact specification of `euclid2Int`. -/
theorem euclid2Int_spec (a b : ℤ) :
    let (g, s, t, u, v) := euclid2Int a b
    s * a + t * b = g ∧ u * a + v * b = 0 ∧ s * v - t * u = 1 ∧
    g.natAbs ≤ max a.natAbs b.natAbs ∧ (a ≠ 0 ∨ b ≠ 0 → 0 < g) ∧
    s.natAbs ≤ max 1 b.natAbs ∧ u.natAbs ≤ max 1 b.natAbs ∧
    t.natAbs ≤ max 1 a.natAbs ∧ v.natAbs ≤ max 1 a.natAbs := by
  have hn := euclid2Nat_spec a.natAbs b.natAbs
  dsimp only [euclid2Int]
  rcases h : euclid2Nat a.natAbs b.natAbs with ⟨g, s0, t0, u0, v0⟩
  rw [h] at hn
  obtain ⟨h1, h2, hdet, hgle, hgpos, hs0, hu0, ht0, hv0⟩ := hn
  set sa : ℤ := if a < 0 then -1 else 1
  set sb : ℤ := if b < 0 then -1 else 1
  have hsa_sq : sa * sa = 1 := by dsimp only [sa]; split_ifs <;> decide
  have hsb_sq : sb * sb = 1 := by dsimp only [sb]; split_ifs <;> decide
  have hsa_abs : sa.natAbs = 1 := by dsimp only [sa]; split_ifs <;> decide
  have hsb_abs : sb.natAbs = 1 := by dsimp only [sb]; split_ifs <;> decide
  have ha_eq : sa * a = (a.natAbs : ℤ) := by
    dsimp only [sa]; split_ifs with ha
    · have := Int.ofNat_natAbs_of_nonpos (le_of_lt ha); linarith
    · have := Int.natAbs_of_nonneg (not_lt.mp ha); linarith
  have hb_eq : sb * b = (b.natAbs : ℤ) := by
    dsimp only [sb]; split_ifs with hb
    · have := Int.ofNat_natAbs_of_nonpos (le_of_lt hb); linarith
    · have := Int.natAbs_of_nonneg (not_lt.mp hb); linarith
  refine ⟨?_, ?_, ?_, by simpa using hgle, fun hab => ?_, ?_, ?_, ?_, ?_⟩
  · calc sa * s0 * a + sb * t0 * b = s0 * (sa * a) + t0 * (sb * b) := by ring
      _ = s0 * (a.natAbs : ℤ) + t0 * (b.natAbs : ℤ) := by rw [ha_eq, hb_eq]
      _ = (g : ℤ) := h1
  · calc sb * u0 * a + sa * v0 * b
        = sb * sa * (u0 * (sa * a) + v0 * (sb * b)) -
            sb * (sa * sa - 1) * u0 * a - sa * (sb * sb - 1) * v0 * b := by ring
      _ = sb * sa * (u0 * (a.natAbs : ℤ) + v0 * (b.natAbs : ℤ)) := by
            rw [hsa_sq, hsb_sq, ha_eq, hb_eq]; ring
      _ = 0 := by rw [h2, mul_zero]
  · calc sa * s0 * (sa * v0) - sb * t0 * (sb * u0)
        = (sa * sa) * (s0 * v0) - (sb * sb) * (t0 * u0) := by ring
      _ = s0 * v0 - t0 * u0 := by rw [hsa_sq, hsb_sq]; ring
      _ = 1 := hdet
  · have hab' : a.natAbs ≠ 0 ∨ b.natAbs ≠ 0 := by
      rcases hab with ha | hb
      · exact Or.inl (Int.natAbs_ne_zero.mpr ha)
      · exact Or.inr (Int.natAbs_ne_zero.mpr hb)
    exact_mod_cast hgpos hab'
  · rw [Int.natAbs_mul, hsa_abs, one_mul]; exact hs0
  · rw [Int.natAbs_mul, hsb_abs, one_mul]; exact hu0
  · rw [Int.natAbs_mul, hsb_abs, one_mul]; exact ht0
  · rw [Int.natAbs_mul, hsa_abs, one_mul]; exact hv0

/-! ### Unimodular Vector Completion (`euclidUnimodular`) -/

private structure UnimodInv (p H : ℕ) (h : List ℤ) (k : ℕ) (st : UnimodState) : Prop where
  cur_len : st.1.length = p
  U_rows : st.2.1.length = p
  U_cols : ∀ row ∈ st.2.1, row.length = p
  Uinv_rows : st.2.2.length = p
  Uinv_cols : ∀ row ∈ st.2.2, row.length = p
  mul_right : intMatOfList p p st.2.1 * intMatOfList p p st.2.2 = 1
  mul_left : intMatOfList p p st.2.2 * intMatOfList p p st.2.1 = 1
  cur_eq : ∀ col : Fin p,
    ∑ r : Fin p, intVecOfList p h r * intMatOfList p p st.2.1 r col = intVecOfList p st.1 col
  prefix_zero : ∀ j : Fin p, j.val < k → intVecOfList p st.1 j = 0
  cur_bound : ∀ j : Fin p, (intVecOfList p st.1 j).natAbs ≤ H
  U_bound : ∀ r c : Fin p, (intMatOfList p p st.2.1 r c).natAbs ≤ (2 * H) ^ k
  Uinv_bound : ∀ r c : Fin p, (intMatOfList p p st.2.2 r c).natAbs ≤ (2 * H) ^ k

private lemma unimodInv_init {p H : ℕ} (h : List ℤ) (_hH : 1 ≤ H)
    (hh : ∀ j : Fin p, (h.getD j.val 0).natAbs ≤ H) :
    let cur0 := (List.range p).map fun j => h.getD j 0
    let idMat := (List.range p).map fun r =>
      (List.range p).map fun c => if r == c then (1 : ℤ) else 0
    UnimodInv p H h 0 (cur0, idMat, idMat) := by
  dsimp only
  set cur0 := (List.range p).map fun j => h.getD j 0
  set idMat := (List.range p).map fun r =>
    (List.range p).map fun c => if r == c then (1 : ℤ) else 0
  have hid : intMatOfList p p idMat = 1 := by
    ext r c
    simp only [intMatOfList_apply]
    rw [List.getD_eq_getElem (l := idMat) _ (by simp [idMat, r.isLt])]
    dsimp only [idMat]
    rw [List.getElem_map, List.getElem_range,
      List.getD_eq_getElem _ _ (by simp [c.isLt]), List.getElem_map, List.getElem_range,
      Matrix.one_apply]
    by_cases hrc : r = c
    · subst hrc; simp
    · have hv : r.val ≠ c.val := fun hv => hrc (Fin.ext hv)
      simp [hrc, hv]
  have hcur : intVecOfList p cur0 = intVecOfList p h := by
    ext j
    simp only [intVecOfList_apply]; dsimp only [cur0]
    rw [List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_map, List.getElem_range]
  refine
    { cur_len := by simp [cur0]
      U_rows := by simp [idMat]
      U_cols := fun row hrow => by
        simp only [idMat, List.mem_map, List.mem_range] at hrow
        obtain ⟨_, _, rfl⟩ := hrow; simp
      Uinv_rows := by simp [idMat]
      Uinv_cols := fun row hrow => by
        simp only [idMat, List.mem_map, List.mem_range] at hrow
        obtain ⟨_, _, rfl⟩ := hrow; simp
      mul_right := by rw [hid, Matrix.mul_one]
      mul_left := by rw [hid, Matrix.mul_one]
      cur_eq := fun col => by
        rw [hid, hcur]
        simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
      prefix_zero := fun j hj => by omega
      cur_bound := fun j => by rw [hcur]; exact hh j
      U_bound := fun r c => by
        rw [hid, Matrix.one_apply]; split_ifs <;> simp
      Uinv_bound := fun r c => by
        rw [hid, Matrix.one_apply]; split_ifs <;> simp }

private lemma unimodInv_step {p H k : ℕ} {h : List ℤ} {st : UnimodState}
    (hk : k < p - 1) (hH : 1 ≤ H) (hinv : UnimodInv p H h k st) :
    UnimodInv p H h (k + 1) (euclidUnimodularStep p st k) := by
  have hp : 1 ≤ p := by omega
  have hkp : k < p := by omega
  have hp1_lt : p - 1 < p := by omega
  have hk_ne_p1 : k ≠ p - 1 := by omega
  rcases st with ⟨cur, U, Uinv⟩
  dsimp only [euclidUnimodularStep]
  set a := cur.getD (p - 1) 0
  set b := cur.getD k 0
  have hpow_step : (2 * H) ^ k ≤ (2 * H) ^ (k + 1) := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_right _ (by omega)
  by_cases hab : a = 0 ∧ b = 0
  · simp only [hab.1, hab.2, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    refine
      { cur_len := hinv.cur_len
        U_rows := hinv.U_rows
        U_cols := hinv.U_cols
        Uinv_rows := hinv.Uinv_rows
        Uinv_cols := hinv.Uinv_cols
        mul_right := hinv.mul_right
        mul_left := hinv.mul_left
        cur_eq := hinv.cur_eq
        prefix_zero := fun j hj => by
          by_cases hjk : j.val < k
          · exact hinv.prefix_zero j hjk
          · have hjeq : j.val = k := by omega
            rw [intVecOfList_apply, hjeq]; exact hab.2
        cur_bound := hinv.cur_bound
        U_bound := fun r c => le_trans (hinv.U_bound r c) hpow_step
        Uinv_bound := fun r c => le_trans (hinv.Uinv_bound r c) hpow_step }
  · have hcond : (a == 0 && b == 0) = false := by
      cases ha : a == 0 <;> cases hb : b == 0 <;> simp_all
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    have he := euclid2Int_spec a b
    rcases heq : euclid2Int a b with ⟨g, s, t, u, v⟩
    rw [heq] at he
    obtain ⟨hsa_tb, hua_vb, hdet, hgle, _, hs_le, hu_le, ht_le, hv_le⟩ := he
    have ha_le : a.natAbs ≤ H := hinv.cur_bound ⟨p - 1, hp1_lt⟩
    have hb_le : b.natAbs ≤ H := hinv.cur_bound ⟨k, hkp⟩
    have hs_H : s.natAbs ≤ H := le_trans hs_le (max_le hH hb_le)
    have hu_H : u.natAbs ≤ H := le_trans hu_le (max_le hH hb_le)
    have ht_H : t.natAbs ≤ H := le_trans ht_le (max_le hH ha_le)
    have hv_H : v.natAbs ≤ H := le_trans hv_le (max_le hH ha_le)
    set cur' := (List.range p).map fun j =>
      if j == p - 1 then g else if j == k then 0 else cur.getD j 0
    set U' := (List.range p).map fun r =>
      let row := U.getD r []
      let up := row.getD (p - 1) 0
      let ui := row.getD k 0
      (List.range p).map fun c =>
        if c == p - 1 then s * up + t * ui
        else if c == k then u * up + v * ui
        else row.getD c 0
    set rowP := Uinv.getD (p - 1) []
    set rowI := Uinv.getD k []
    set Uinv' := (List.range p).map fun r =>
      if r == p - 1 then
        (List.range p).map fun c => v * rowP.getD c 0 - u * rowI.getD c 0
      else if r == k then
        (List.range p).map fun c => -t * rowP.getD c 0 + s * rowI.getD c 0
      else
        (List.range p).map fun c => (Uinv.getD r []).getD c 0
    -- Define the `2 × 2` elementary unimodular matrix `E` and its inverse `Einv`!
    let pFin : Fin p := ⟨p - 1, hp1_lt⟩
    let kFin : Fin p := ⟨k, hkp⟩
    have hpk_ne : pFin ≠ kFin := fun h => hk_ne_p1 (congrArg Fin.val h).symm
    let E : Matrix (Fin p) (Fin p) ℤ := Matrix.of fun r c =>
      if r = pFin then
        if c = pFin then s else if c = kFin then u else 0
      else if r = kFin then
        if c = pFin then t else if c = kFin then v else 0
      else if r = c then 1 else 0
    let Einv : Matrix (Fin p) (Fin p) ℤ := Matrix.of fun r c =>
      if r = pFin then
        if c = pFin then v else if c = kFin then -u else 0
      else if r = kFin then
        if c = pFin then -t else if c = kFin then s else 0
      else if r = c then 1 else 0
    have hEE : E * Einv = 1 := by
      ext r c
      rw [Matrix.mul_apply, Matrix.one_apply]
      by_cases hrp : r = pFin
      · subst hrp
        rw [← Finset.sum_subset (s₁ := {pFin, kFin}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hpk_ne]
          simp only [E, Einv, Matrix.of_apply, ↓reduceIte, Ne.symm hpk_ne]
          by_cases hcp : c = pFin
          · subst hcp; simp only [↓reduceIte]; linarith
          · by_cases hck : c = kFin
            · subst hck; simp only [↓reduceIte, hpk_ne, Ne.symm hpk_ne]; ring
            · simp [hcp, hck, Ne.symm hcp]
        · intro l _ hl
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
          simp [E, hl.1, hl.2]
      · by_cases hrk : r = kFin
        · subst hrk
          rw [← Finset.sum_subset (s₁ := {pFin, kFin}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair hpk_ne]
            simp only [E, Einv, Matrix.of_apply, ↓reduceIte, Ne.symm hpk_ne]
            by_cases hcp : c = pFin
            · subst hcp; simp only [↓reduceIte, Ne.symm hpk_ne]; ring
            · by_cases hck : c = kFin
              · subst hck; simp only [↓reduceIte, Ne.symm hpk_ne]; linarith
              · simp [hcp, hck, Ne.symm hck]
          · intro l _ hl
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
            simp [E, Ne.symm hpk_ne, hl.1, hl.2]
        · rw [Finset.sum_eq_single r]
          · simp [E, Einv, hrp, hrk]
          · intro l _ hlr; simp [E, hrp, hrk, Ne.symm hlr]
          · intro hm; exact absurd (Finset.mem_univ r) hm
    have hEinvE : Einv * E = 1 := by
      ext r c
      rw [Matrix.mul_apply, Matrix.one_apply]
      by_cases hrp : r = pFin
      · subst hrp
        rw [← Finset.sum_subset (s₁ := {pFin, kFin}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hpk_ne]
          simp only [E, Einv, Matrix.of_apply, ↓reduceIte, Ne.symm hpk_ne]
          by_cases hcp : c = pFin
          · subst hcp; simp only [↓reduceIte]; linarith
          · by_cases hck : c = kFin
            · subst hck; simp only [↓reduceIte, hpk_ne, Ne.symm hpk_ne]; ring
            · simp [hcp, hck, Ne.symm hcp]
        · intro l _ hl
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
          simp [Einv, hl.1, hl.2]
      · by_cases hrk : r = kFin
        · subst hrk
          rw [← Finset.sum_subset (s₁ := {pFin, kFin}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair hpk_ne]
            simp only [E, Einv, Matrix.of_apply, ↓reduceIte, Ne.symm hpk_ne]
            by_cases hcp : c = pFin
            · subst hcp; simp only [↓reduceIte, Ne.symm hpk_ne]; ring
            · by_cases hck : c = kFin
              · subst hck; simp only [↓reduceIte, Ne.symm hpk_ne]; linarith
              · simp [hcp, hck, Ne.symm hck]
          · intro l _ hl
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
            simp [Einv, Ne.symm hpk_ne, hl.1, hl.2]
        · rw [Finset.sum_eq_single r]
          · simp [E, Einv, hrp, hrk]
          · intro l _ hlr; simp [Einv, hrp, hrk, Ne.symm hlr]
          · intro hm; exact absurd (Finset.mem_univ r) hm
    have hU'_mat : intMatOfList p p U' = intMatOfList p p U * E := by
      ext r c
      simp only [intMatOfList_apply]
      rw [List.getD_eq_getElem (l := U') _ (by simp [U', r.isLt])]
      dsimp only [U']
      rw [List.getElem_map, List.getElem_range,
        List.getD_eq_getElem _ _ (by simp [c.isLt]), List.getElem_map, List.getElem_range,
        Matrix.mul_apply]
      by_cases hcp : c = pFin
      · subst hcp
        rw [← Finset.sum_subset (s₁ := {pFin, kFin}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hpk_ne]
          simp only [E, Matrix.of_apply, ↓reduceIte, Ne.symm hpk_ne, pFin, kFin,
            beq_self_eq_true, intMatOfList_apply]
          ring
        · intro l _ hl
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
          simp [E, hl.1, hl.2]
      · by_cases hck : c = kFin
        · subst hck
          rw [← Finset.sum_subset (s₁ := {pFin, kFin}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair hpk_ne]
            have hne_val : (k == p - 1) = false := beq_eq_false_iff_ne.mpr hk_ne_p1
            simp only [E, Matrix.of_apply, ↓reduceIte, Ne.symm hpk_ne, pFin, kFin,
              hne_val, Bool.false_eq_true, beq_self_eq_true, intMatOfList_apply]
            ring
          · intro l _ hl
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
            simp [E, hl.1, hl.2]
        · rw [Finset.sum_eq_single c]
          · have h1 : (c.val == p - 1) = false :=
              beq_eq_false_iff_ne.mpr (fun hv => hcp (Fin.ext hv))
            have h2 : (c.val == k) = false :=
              beq_eq_false_iff_ne.mpr (fun hv => hck (Fin.ext hv))
            simp [E, hcp, hck, h1, h2, intMatOfList_apply]
          · intro l _ hlc
            by_cases hlp : l = pFin
            · subst hlp; simp [E, hcp, hck]
            · by_cases hlk : l = kFin
              · subst hlk; simp [E, Ne.symm hpk_ne, hcp, hck]
              · simp [E, hlp, hlk, hlc]
          · intro hm; exact absurd (Finset.mem_univ c) hm
    have hUinv'_mat : intMatOfList p p Uinv' = Einv * intMatOfList p p Uinv := by
      ext r c
      simp only [intMatOfList_apply]
      rw [List.getD_eq_getElem (l := Uinv') _ (by simp [Uinv', r.isLt])]
      dsimp only [Uinv']
      rw [List.getElem_map, List.getElem_range, Matrix.mul_apply]
      by_cases hrp : r = pFin
      · subst hrp
        rw [← Finset.sum_subset (s₁ := {pFin, kFin}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hpk_ne]
          simp only [Einv, Matrix.of_apply, ↓reduceIte, Ne.symm hpk_ne, pFin, kFin,
            beq_self_eq_true]
          rw [List.getD_eq_getElem _ _ (by simp [c.isLt]), List.getElem_map, List.getElem_range]
          simp only [intMatOfList_apply, rowP, rowI]
          ring
        · intro l _ hl
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
          simp [Einv, hl.1, hl.2]
      · by_cases hrk : r = kFin
        · subst hrk
          rw [← Finset.sum_subset (s₁ := {pFin, kFin}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair hpk_ne]
            have hne_val : (k == p - 1) = false := beq_eq_false_iff_ne.mpr hk_ne_p1
            simp only [Einv, Matrix.of_apply, ↓reduceIte, Ne.symm hpk_ne, pFin, kFin,
              hne_val, Bool.false_eq_true, beq_self_eq_true]
            rw [List.getD_eq_getElem _ _ (by simp [c.isLt]), List.getElem_map, List.getElem_range]
            simp only [intMatOfList_apply, rowP, rowI]
          · intro l _ hl
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
            simp [Einv, Ne.symm hpk_ne, hl.1, hl.2]
        · have h1 : (r.val == p - 1) = false :=
            beq_eq_false_iff_ne.mpr (fun hv => hrp (Fin.ext hv))
          have h2 : (r.val == k) = false :=
            beq_eq_false_iff_ne.mpr (fun hv => hrk (Fin.ext hv))
          simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
          rw [List.getD_eq_getElem _ _ (by simp [c.isLt]), List.getElem_map, List.getElem_range]
          rw [Finset.sum_eq_single r]
          · simp [Einv, hrp, hrk, intMatOfList_apply]
          · intro l _ hlr; simp [Einv, hrp, hrk, Ne.symm hlr]
          · intro hm; exact absurd (Finset.mem_univ r) hm
    have hcur'_apply : ∀ j : Fin p,
        intVecOfList p cur' j =
          if j = pFin then g else if j = kFin then 0 else intVecOfList p cur j := by
      intro j
      simp only [intVecOfList_apply]
      rw [List.getD_eq_getElem (l := cur') _ (by simp [cur', j.isLt])]
      dsimp only [cur']
      rw [List.getElem_map, List.getElem_range]
      by_cases hjp : j = pFin
      · subst hjp; simp [pFin]
      · by_cases hjk : j = kFin
        · subst hjk
          have hne : (k == p - 1) = false := beq_eq_false_iff_ne.mpr hk_ne_p1
          simp [pFin, kFin, hne, Ne.symm hpk_ne]
        · have h1 : (j.val == p - 1) = false :=
            beq_eq_false_iff_ne.mpr (fun hv => hjp (Fin.ext hv))
          have h2 : (j.val == k) = false :=
            beq_eq_false_iff_ne.mpr (fun hv => hjk (Fin.ext hv))
          simp [hjp, hjk, h1, h2]
    refine
      { cur_len := by simp [cur']
        U_rows := by simp [U']
        U_cols := fun row hrow => by
          simp only [U', List.mem_map, List.mem_range] at hrow
          obtain ⟨_, _, rfl⟩ := hrow; simp
        Uinv_rows := by simp [Uinv']
        Uinv_cols := fun row hrow => by
          simp only [Uinv', List.mem_map, List.mem_range] at hrow
          obtain ⟨r, _, rfl⟩ := hrow
          split_ifs <;> simp
        mul_right := by
          rw [hU'_mat, hUinv'_mat, Matrix.mul_assoc, ← Matrix.mul_assoc E, hEE, Matrix.one_mul,
            hinv.mul_right]
        mul_left := by
          rw [hUinv'_mat, hU'_mat, Matrix.mul_assoc, ← Matrix.mul_assoc (intMatOfList p p Uinv),
            hinv.mul_left, Matrix.one_mul, hEinvE]
        cur_eq := fun col => by
          rw [hU'_mat, hcur'_apply col]
          have hsum_mat : ∑ r : Fin p,
              intVecOfList p h r * (intMatOfList p p U * E) r col =
              ∑ l : Fin p, intVecOfList p cur l * E l col := by
            simp_rw [Matrix.mul_apply, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [← hinv.cur_eq l, Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => by ring
          rw [hsum_mat]
          by_cases hcp : col = pFin
          · subst hcp
            rw [← Finset.sum_subset (s₁ := {pFin, kFin}) (Finset.subset_univ _)]
            · rw [Finset.sum_pair hpk_ne]
              simp only [E, Matrix.of_apply, ↓reduceIte, Ne.symm hpk_ne]
              change a * s + b * t = g; linarith
            · intro l _ hl
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
              simp [E, hl.1, hl.2]
          · by_cases hck : col = kFin
            · subst hck
              rw [← Finset.sum_subset (s₁ := {pFin, kFin}) (Finset.subset_univ _)]
              · rw [Finset.sum_pair hpk_ne]
                simp only [E, Matrix.of_apply, ↓reduceIte, Ne.symm hpk_ne]
                change a * u + b * v = 0; linarith
              · intro l _ hl
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
                simp [E, hl.1, hl.2]
            · simp only [hcp, hck, ↓reduceIte]
              rw [Finset.sum_eq_single col]
              · simp [E, hcp, hck]
              · intro l _ hlc
                by_cases hlp : l = pFin
                · subst hlp; simp [E, hcp, hck]
                · by_cases hlk : l = kFin
                  · subst hlk; simp [E, Ne.symm hpk_ne, hcp, hck]
                  · simp [E, hlp, hlk, hlc]
              · intro hm; exact absurd (Finset.mem_univ col) hm
        prefix_zero := fun j hj => by
          rw [hcur'_apply j]
          have hjp : j ≠ pFin := fun hv => by
            have := congrArg Fin.val hv; dsimp [pFin] at this; omega
          simp only [hjp, ↓reduceIte]
          by_cases hjk : j = kFin
          · simp [hjk]
          · simp only [hjk, ↓reduceIte]
            exact hinv.prefix_zero j (by
              have : j.val ≠ k := fun hv => hjk (Fin.ext hv); omega)
        cur_bound := fun j => by
          rw [hcur'_apply j]
          split_ifs
          · exact le_trans hgle (max_le ha_le hb_le)
          · simp
          · exact hinv.cur_bound j
        U_bound := fun r c => by
          rw [hU'_mat, Matrix.mul_apply]
          by_cases hcp : c = pFin
          · subst hcp
            rw [← Finset.sum_subset (s₁ := {pFin, kFin}) (Finset.subset_univ _)]
            · rw [Finset.sum_pair hpk_ne]
              simp only [E, Matrix.of_apply, ↓reduceIte, Ne.symm hpk_ne]
              calc (intMatOfList p p U r pFin * s + intMatOfList p p U r kFin * t).natAbs
                  ≤ (intMatOfList p p U r pFin * s).natAbs +
                      (intMatOfList p p U r kFin * t).natAbs := Int.natAbs_add_le _ _
                _ = (intMatOfList p p U r pFin).natAbs * s.natAbs +
                      (intMatOfList p p U r kFin).natAbs * t.natAbs := by
                      rw [Int.natAbs_mul, Int.natAbs_mul]
                _ ≤ (2 * H) ^ k * H + (2 * H) ^ k * H :=
                      Nat.add_le_add (Nat.mul_le_mul (hinv.U_bound r pFin) hs_H)
                        (Nat.mul_le_mul (hinv.U_bound r kFin) ht_H)
                _ = (2 * H) ^ (k + 1) := by rw [pow_succ]; ring
            · intro l _ hl
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
              simp [E, hl.1, hl.2]
          · by_cases hck : c = kFin
            · subst hck
              rw [← Finset.sum_subset (s₁ := {pFin, kFin}) (Finset.subset_univ _)]
              · rw [Finset.sum_pair hpk_ne]
                simp only [E, Matrix.of_apply, ↓reduceIte, Ne.symm hpk_ne]
                calc (intMatOfList p p U r pFin * u + intMatOfList p p U r kFin * v).natAbs
                    ≤ (intMatOfList p p U r pFin * u).natAbs +
                        (intMatOfList p p U r kFin * v).natAbs := Int.natAbs_add_le _ _
                  _ = (intMatOfList p p U r pFin).natAbs * u.natAbs +
                        (intMatOfList p p U r kFin).natAbs * v.natAbs := by
                        rw [Int.natAbs_mul, Int.natAbs_mul]
                  _ ≤ (2 * H) ^ k * H + (2 * H) ^ k * H :=
                        Nat.add_le_add (Nat.mul_le_mul (hinv.U_bound r pFin) hu_H)
                          (Nat.mul_le_mul (hinv.U_bound r kFin) hv_H)
                  _ = (2 * H) ^ (k + 1) := by rw [pow_succ]; ring
              · intro l _ hl
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
                simp [E, hl.1, hl.2]
            · rw [Finset.sum_eq_single c]
              · simp only [E, Matrix.of_apply, hcp, hck, ↓reduceIte, mul_one]
                exact le_trans (hinv.U_bound r c) hpow_step
              · intro l _ hlc
                by_cases hlp : l = pFin
                · subst hlp; simp [E, hcp, hck]
                · by_cases hlk : l = kFin
                  · subst hlk; simp [E, Ne.symm hpk_ne, hcp, hck]
                  · simp [E, hlp, hlk, hlc]
              · intro hm; exact absurd (Finset.mem_univ c) hm
        Uinv_bound := fun r c => by
          rw [hUinv'_mat, Matrix.mul_apply]
          by_cases hrp : r = pFin
          · subst hrp
            rw [← Finset.sum_subset (s₁ := {pFin, kFin}) (Finset.subset_univ _)]
            · rw [Finset.sum_pair hpk_ne]
              simp only [Einv, Matrix.of_apply, ↓reduceIte, Ne.symm hpk_ne]
              calc (v * intMatOfList p p Uinv pFin c + -u * intMatOfList p p Uinv kFin c).natAbs
                  ≤ (v * intMatOfList p p Uinv pFin c).natAbs +
                      (-u * intMatOfList p p Uinv kFin c).natAbs := Int.natAbs_add_le _ _
                _ = v.natAbs * (intMatOfList p p Uinv pFin c).natAbs +
                      u.natAbs * (intMatOfList p p Uinv kFin c).natAbs := by
                      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_neg]
                _ ≤ H * (2 * H) ^ k + H * (2 * H) ^ k :=
                      Nat.add_le_add (Nat.mul_le_mul hv_H (hinv.Uinv_bound pFin c))
                        (Nat.mul_le_mul hu_H (hinv.Uinv_bound kFin c))
                _ = (2 * H) ^ (k + 1) := by rw [pow_succ]; ring
            · intro l _ hl
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
              simp [Einv, hl.1, hl.2]
          · by_cases hrk : r = kFin
            · subst hrk
              rw [← Finset.sum_subset (s₁ := {pFin, kFin}) (Finset.subset_univ _)]
              · rw [Finset.sum_pair hpk_ne]
                simp only [Einv, Matrix.of_apply, ↓reduceIte, Ne.symm hpk_ne]
                calc (-t * intMatOfList p p Uinv pFin c + s * intMatOfList p p Uinv kFin c).natAbs
                    ≤ (-t * intMatOfList p p Uinv pFin c).natAbs +
                        (s * intMatOfList p p Uinv kFin c).natAbs := Int.natAbs_add_le _ _
                  _ = t.natAbs * (intMatOfList p p Uinv pFin c).natAbs +
                        s.natAbs * (intMatOfList p p Uinv kFin c).natAbs := by
                        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_neg]
                  _ ≤ H * (2 * H) ^ k + H * (2 * H) ^ k :=
                        Nat.add_le_add (Nat.mul_le_mul ht_H (hinv.Uinv_bound pFin c))
                          (Nat.mul_le_mul hs_H (hinv.Uinv_bound kFin c))
                  _ = (2 * H) ^ (k + 1) := by rw [pow_succ]; ring
              · intro l _ hl
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
                simp [Einv, Ne.symm hpk_ne, hl.1, hl.2]
            · rw [Finset.sum_eq_single r]
              · simp only [Einv, Matrix.of_apply, hrp, hrk, ↓reduceIte, one_mul]
                exact le_trans (hinv.Uinv_bound r c) hpow_step
              · intro l _ hlr; simp [Einv, hrp, hrk, Ne.symm hlr]
              · intro hm; exact absurd (Finset.mem_univ r) hm }

/-- Intermediate entry bound at every step of `euclidUnimodular` (used to prove polynomial-time
computability of `euclidUnimodular`). -/
theorem euclidUnimodular_fold_bound {p H k : ℕ} (h : List ℤ) (hk : k ≤ p - 1) (hH : 1 ≤ H)
    (hh : ∀ j : Fin p, (h.getD j.val 0).natAbs ≤ H) :
    let cur0 := (List.range p).map fun j => h.getD j 0
    let idMat := (List.range p).map fun r =>
      (List.range p).map fun c => if r == c then (1 : ℤ) else 0
    let st := (List.range k).foldl (euclidUnimodularStep p) (cur0, idMat, idMat)
    st.1.length = p ∧ (∀ x ∈ st.1, x.natAbs ≤ H) ∧
    st.2.1.length = p ∧ (∀ row ∈ st.2.1, row.length = p ∧ ∀ x ∈ row, x.natAbs ≤ (2 * H) ^ k) ∧
    st.2.2.length = p ∧ (∀ row ∈ st.2.2, row.length = p ∧ ∀ x ∈ row, x.natAbs ≤ (2 * H) ^ k) := by
  have hinv : UnimodInv p H h k
      ((List.range k).foldl (euclidUnimodularStep p)
        ((List.range p).map (fun j => h.getD j 0),
          (List.range p).map (fun r => (List.range p).map fun c => if r == c then (1 : ℤ) else 0),
          (List.range p).map (fun r => (List.range p).map fun c =>
            if r == c then (1 : ℤ) else 0))) := by
    induction k with
    | zero => exact unimodInv_init h hH hh
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact unimodInv_step (by omega) hH (ih (by omega))
  refine ⟨hinv.cur_len, fun x hx => ?_, hinv.U_rows, fun row hrow => ⟨hinv.U_cols row hrow,
    fun x hx => ?_⟩, hinv.Uinv_rows, fun row hrow => ⟨hinv.Uinv_cols row hrow, fun x hx => ?_⟩⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    have hj' : j < p := hinv.cur_len ▸ hj
    have hq := hinv.cur_bound ⟨j, hj'⟩
    rw [intVecOfList_apply] at hq
    rwa [List.getD_eq_getElem _ _ hj] at hq
  · obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hrow
    obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp hx
    have hr' : r < p := hinv.U_rows ▸ hr
    have hc' : c < p := hinv.U_cols _ (List.getElem_mem hr) ▸ hc
    have hq := hinv.U_bound ⟨r, hr'⟩ ⟨c, hc'⟩
    simp only [intMatOfList_apply] at hq
    rwa [List.getD_eq_getElem _ _ hr, List.getD_eq_getElem _ _ hc] at hq
  · obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hrow
    obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp hx
    have hr' : r < p := hinv.Uinv_rows ▸ hr
    have hc' : c < p := hinv.Uinv_cols _ (List.getElem_mem hr) ▸ hc
    have hq := hinv.Uinv_bound ⟨r, hr'⟩ ⟨c, hc'⟩
    simp only [intMatOfList_apply] at hq
    rwa [List.getD_eq_getElem _ _ hr, List.getD_eq_getElem _ _ hc] at hq

/-- Exact specification of `euclidUnimodular`: given any nonzero `h ∈ ℤ^p` (`p ≥ 1`) with entries
bounded by `H ≥ 1`, returns `(U, Uinv, g)` with `U * Uinv = Uinv * U = 1`, `g ≠ 0`, `|g| ≤ H`,
`hᵀ * U = (0, ..., 0, g)`, and every entry of `U, Uinv` bounded by `(2 * H)^(p - 1)`. -/
theorem euclidUnimodular_spec {p H : ℕ} (hp : 1 ≤ p) (hH : 1 ≤ H) (h : List ℤ)
    (hnz : ∃ j : Fin p, h.getD j.val 0 ≠ 0)
    (hh : ∀ j : Fin p, (h.getD j.val 0).natAbs ≤ H) :
    let (U, Uinv, g) := euclidUnimodular p h
    U.length = p ∧ (∀ row ∈ U, row.length = p) ∧
    Uinv.length = p ∧ (∀ row ∈ Uinv, row.length = p) ∧
    intMatOfList p p U * intMatOfList p p Uinv = 1 ∧
    intMatOfList p p Uinv * intMatOfList p p U = 1 ∧
    g ≠ 0 ∧ g.natAbs ≤ H ∧
    (∀ col : Fin p, ∑ r : Fin p, intVecOfList p h r * intMatOfList p p U r col =
      if col.val = p - 1 then g else 0) ∧
    (∀ r c : Fin p, (intMatOfList p p U r c).natAbs ≤ (2 * H) ^ (p - 1) ∧
      (intMatOfList p p Uinv r c).natAbs ≤ (2 * H) ^ (p - 1)) := by
  have hinv : UnimodInv p H h (p - 1)
      ((List.range (p - 1)).foldl (euclidUnimodularStep p)
        ((List.range p).map (fun j => h.getD j 0),
          (List.range p).map (fun r => (List.range p).map fun c => if r == c then (1 : ℤ) else 0),
          (List.range p).map (fun r => (List.range p).map fun c =>
            if r == c then (1 : ℤ) else 0))) := by
    have hgo : ∀ k ≤ p - 1, UnimodInv p H h k
        ((List.range k).foldl (euclidUnimodularStep p)
          ((List.range p).map (fun j => h.getD j 0),
            (List.range p).map (fun r => (List.range p).map fun c => if r == c then (1 : ℤ) else 0),
            (List.range p).map (fun r => (List.range p).map fun c =>
              if r == c then (1 : ℤ) else 0))) := by
      intro k hk
      induction k with
      | zero => exact unimodInv_init h hH hh
      | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact unimodInv_step (by omega) hH (ih (by omega))
    exact hgo (p - 1) le_rfl
  dsimp only [euclidUnimodular]
  rcases hst : (List.range (p - 1)).foldl (euclidUnimodularStep p) _ with ⟨cur, U, Uinv⟩
  rw [hst] at hinv
  have hcur_eq : ∀ col : Fin p,
      ∑ r : Fin p, intVecOfList p h r * intMatOfList p p U r col =
        if col.val = p - 1 then cur.getD (p - 1) 0 else 0 := by
    intro col
    rw [hinv.cur_eq col]
    by_cases hcp : col.val = p - 1
    · simp only [hcp, ↓reduceIte, intVecOfList_apply]
    · simp only [hcp, ↓reduceIte]
      exact hinv.prefix_zero col (by omega)
  have hg_ne : cur.getD (p - 1) 0 ≠ 0 := by
    intro hg0
    obtain ⟨j₀, hj₀⟩ := hnz
    have hzero : ∀ col : Fin p, ∑ r : Fin p, intVecOfList p h r * intMatOfList p p U r col = 0 := by
      intro col; rw [hcur_eq col, hg0]; simp
    have hrec : intVecOfList p h j₀ =
        ∑ col : Fin p, (∑ r : Fin p, intVecOfList p h r * intMatOfList p p U r col) *
          intMatOfList p p Uinv col j₀ := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      trans ∑ r : Fin p, intVecOfList p h r *
          (intMatOfList p p U * intMatOfList p p Uinv) r j₀
      · rw [hinv.mul_right]
        simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun col _ => by ring
    simp_rw [hzero, zero_mul, Finset.sum_const_zero] at hrec
    exact hj₀ hrec
  refine ⟨hinv.U_rows, hinv.U_cols, hinv.Uinv_rows, hinv.Uinv_cols, hinv.mul_right,
    hinv.mul_left, hg_ne, hinv.cur_bound ⟨p - 1, by omega⟩, hcur_eq,
    fun r c => ⟨hinv.U_bound r c, hinv.Uinv_bound r c⟩⟩

end

end Papers.arxiv_2312_01804
