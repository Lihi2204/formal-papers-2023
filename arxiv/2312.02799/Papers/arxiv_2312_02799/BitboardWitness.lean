/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico Brown, Carson Cheng, Tanner Jacobi,
   Maia Karpovich, Matthias Merzenich, David Raucci, Mitchell Riley, "Conway's Game of Life is
   Omniperiodic", arXiv:2312.02799 (v1), https://arxiv.org/abs/2312.02799v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Dynamics.CellularAutomaton.Bitboard

/-!
# Short-Circuit Bitboard Witness Verification

Fast eager-evaluation bitboard chain verifiers for Conway's Game of Life (`B3/S23`), supporting
the explicit oscillator and strict-volatility verifications in `arXiv:2312.02799v1`
(`omniperiodicity.tex`).

Because `Bool.and` evaluates its left operand completely before stepping into the tail, checking
`checkChain` avoids nested thunk blowup in Lean's kernel on high-period oscillators.

## Main declarations

* `Papers.arxiv_2312_02799.checkOscillator`: short-circuiting minimal-period bitboard verifier.
* `Papers.arxiv_2312_02799.checkStrictlyVolatile`: short-circuiting strict-volatility verifier.
* `Papers.arxiv_2312_02799.isFiniteOscillator_decodeBitboard_of_check`: lifts `checkOscillator`
  to `Dynamics.IsFiniteOscillator Dynamics.conwayLife`.
* `Papers.arxiv_2312_02799.isStrictlyVolatile_decodeBitboard_of_check`: lifts
  `checkStrictlyVolatile` to `Dynamics.IsStrictlyVolatile Dynamics.conwayLife`.

## Source correspondence

* Computational support for Section 2.4, Section 2.5.2, Section 2.7, and the Gallery
  (`lines 720–998`) of `arXiv:2312.02799v1`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_02799

/-- Final state reached after following a non-empty list of transitions starting from `g`. -/
def chainLast : ℕ → List ℕ → ℕ
  | g, [] => g
  | _, g' :: gs => chainLast g' gs

/-- Definitional base case for `chainLast`. -/
@[simp, grind =] theorem chainLast_nil (g : ℕ) : chainLast g [] = g := rfl

/-- Definitional step for `chainLast`. -/
@[simp, grind =] theorem chainLast_cons (g g' : ℕ) (gs : List ℕ) :
    chainLast g (g' :: gs) = chainLast g' gs := rfl

/-- Short-circuiting verifier checking that every state in `g :: gs.dropLast` lies inside `mask`
and steps under `Dynamics.bitboardStep s` to the next state in `gs`. -/
def checkChain (s mask : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | g, g' :: gs =>
      ((g &&& mask == g) && (Dynamics.bitboardStep s g == g')) && checkChain s mask g' gs

/-- Definitional base case for `checkChain`. -/
@[simp, grind =] theorem checkChain_nil (s mask g : ℕ) : checkChain s mask g [] = true := rfl

/-- Definitional step for `checkChain`. -/
@[simp, grind =] theorem checkChain_cons (s mask g g' : ℕ) (gs : List ℕ) :
    checkChain s mask g (g' :: gs) =
      (((g &&& mask == g) && (Dynamics.bitboardStep s g == g')) && checkChain s mask g' gs) :=
  rfl

/-- Short-circuiting check that `g0` does not reappear at any proper divisor `k` of `p` with
`k₀ ≤ k < p` along `gs`. -/
def checkNoSubperiodGo (g0 p : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | k, g :: gs =>
      (if k < p ∧ k ∣ p then g != g0 else true) && checkNoSubperiodGo g0 p (k + 1) gs

/-- Definitional base case for `checkNoSubperiodGo`. -/
@[simp, grind =] theorem checkNoSubperiodGo_nil (g0 p k : ℕ) :
    checkNoSubperiodGo g0 p k [] = true := rfl

/-- Definitional step for `checkNoSubperiodGo`. -/
@[simp, grind =] theorem checkNoSubperiodGo_cons (g0 p k g : ℕ) (gs : List ℕ) :
    checkNoSubperiodGo g0 p k (g :: gs) =
      ((if k < p ∧ k ∣ p then g != g0 else true) && checkNoSubperiodGo g0 p (k + 1) gs) :=
  rfl

/-- Combined kernel-friendly certificate that `g0` on a `W × H` bitboard is a Conway's Game of Life
finite oscillator of exact minimal period `p` following trace `gs`. -/
def checkOscillator (W H p g0 : ℕ) (gs : List ℕ) : Bool :=
  ((((3 ≤ W && 3 ≤ H) && (0 < p && 0 < g0)) &&
      (gs.length == p && chainLast g0 gs == g0)) &&
    checkChain (2 ^ W) (Dynamics.interiorMask W H) g0 gs) &&
    checkNoSubperiodGo g0 p 1 gs

/-- Definitional expansion of `checkOscillator`. -/
theorem checkOscillator_def (W H p g0 : ℕ) (gs : List ℕ) :
    checkOscillator W H p g0 gs =
      (((((3 ≤ W && 3 ≤ H) && (0 < p && 0 < g0)) &&
          (gs.length == p && chainLast g0 gs == g0)) &&
        checkChain (2 ^ W) (Dynamics.interiorMask W H) g0 gs) &&
        checkNoSubperiodGo g0 p 1 gs) := rfl

/-- Auxiliary check that every proper divisor `1 ≤ k < p` of `p` toggles every ever-live bit in
`ever` along the orbit `orb`. -/
def checkDiffDivisorsGo (orb : List ℕ) (ever p : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
      (if k + 1 < p ∧ k + 1 ∣ p then
        (ever &&& Dynamics.bitboardDiffMask orb (k + 1)) == ever
      else true) && checkDiffDivisorsGo orb ever p k

/-- Definitional base case for `checkDiffDivisorsGo`. -/
@[simp, grind =] theorem checkDiffDivisorsGo_zero (orb : List ℕ) (ever p : ℕ) :
    checkDiffDivisorsGo orb ever p 0 = true := rfl

/-- Definitional step for `checkDiffDivisorsGo`. -/
@[simp, grind =] theorem checkDiffDivisorsGo_succ (orb : List ℕ) (ever p k : ℕ) :
    checkDiffDivisorsGo orb ever p (k + 1) =
      ((if k + 1 < p ∧ k + 1 ∣ p then
          (ever &&& Dynamics.bitboardDiffMask orb (k + 1)) == ever
        else true) && checkDiffDivisorsGo orb ever p k) := rfl

/-- Combined certificate that `g0` on a `W × H` bitboard is a strictly volatile Conway's Game of
Life oscillator of exact minimal period `p` following trace `gs`. -/
def checkStrictlyVolatile (W H p g0 : ℕ) (gs : List ℕ) : Bool :=
  let orb := g0 :: gs.dropLast
  let ever := Dynamics.bitboardEverMask orb
  checkOscillator W H p g0 gs && checkDiffDivisorsGo orb ever p p

/-- Definitional expansion of `checkStrictlyVolatile`. -/
theorem checkStrictlyVolatile_def (W H p g0 : ℕ) (gs : List ℕ) :
    checkStrictlyVolatile W H p g0 gs =
      (let orb := g0 :: gs.dropLast
       let ever := Dynamics.bitboardEverMask orb
       checkOscillator W H p g0 gs && checkDiffDivisorsGo orb ever p p) := rfl

/-- Soundness of `checkChain` against `Dynamics.safeBitboardIter` at the end of the trace. -/
theorem safeBitboardIter_eq_some_of_checkChain {s mask g0 : ℕ} {gs : List ℕ}
    (h : checkChain s mask g0 gs = true) :
    Dynamics.safeBitboardIter s mask gs.length (some g0) = some (chainLast g0 gs) := by
  induction gs generalizing g0 with
  | nil => rfl
  | cons g' gs ih =>
    rw [checkChain_cons, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
    rcases h with ⟨⟨hmask, hstep⟩, htail⟩
    rw [List.length_cons, Dynamics.safeBitboardIter_succ, Dynamics.safeBitboardStep_some]
    simp only [hmask, ↓reduceIte, hstep, chainLast_cons]
    exact ih htail

/-- Soundness of `checkChain` against `Dynamics.safeBitboardIter` at every intermediate prefix
`k ≤ gs.length`. -/
theorem safeBitboardIter_getElem_of_checkChain {s mask g0 : ℕ} {gs : List ℕ}
    (h : checkChain s mask g0 gs = true) {k : ℕ} (hk : k ≤ gs.length) :
    Dynamics.safeBitboardIter s mask k (some g0) =
      some ((g0 :: gs)[k]'(Nat.lt_succ_of_le hk)) := by
  induction gs generalizing g0 k with
  | nil =>
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    rfl
  | cons g' gs ih =>
    rw [checkChain_cons, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
    rcases h with ⟨⟨hmask, hstep⟩, htail⟩
    cases k with
    | zero => rfl
    | succ k =>
      rw [Dynamics.safeBitboardIter_succ, Dynamics.safeBitboardStep_some]
      simp only [hmask, ↓reduceIte, hstep]
      exact ih htail (Nat.le_of_succ_le_succ hk)

/-- Soundness of `checkNoSubperiodGo`: every divisor index `k₀ + i < p` along `gs` differs from
`g0`. -/
theorem ne_of_checkNoSubperiodGo {g0 p k₀ : ℕ} {gs : List ℕ}
    (h : checkNoSubperiodGo g0 p k₀ gs = true)
    {i : ℕ} (hi : i < gs.length) (hlt : k₀ + i < p) (hdvd : k₀ + i ∣ p) :
    gs[i] ≠ g0 := by
  induction gs generalizing k₀ i with
  | nil => cases hi
  | cons g gs ih =>
    rw [checkNoSubperiodGo_cons, Bool.and_eq_true] at h
    cases i with
    | zero =>
      rw [Nat.add_zero] at hlt hdvd
      have h1 := h.1
      simp only [hlt, hdvd, and_self, ↓reduceIte, bne_iff_ne, ne_eq] at h1
      exact h1
    | succ i =>
      have hk : k₀ + 1 + i = k₀ + (i + 1) := by omega
      exact ih h.2 (Nat.lt_of_succ_lt_succ hi) (hk ▸ hlt) (hk ▸ hdvd)

/-- Soundness of `checkChain` against `Dynamics.bitboardOrbit` on any non-empty trace. -/
theorem bitboardOrbit_eq_of_checkChain {s mask g0 : ℕ} {gs : List ℕ}
    (hne : gs ≠ []) (h : checkChain s mask g0 gs = true) :
    Dynamics.bitboardOrbit s gs.length g0 = g0 :: gs.dropLast := by
  induction gs generalizing g0 with
  | nil => exact absurd rfl hne
  | cons g' gs ih =>
    rw [checkChain_cons, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
    rcases h with ⟨⟨_, hstep⟩, htail⟩
    cases gs with
    | nil =>
      simp only [List.length_singleton, Dynamics.bitboardOrbit_succ, Dynamics.bitboardOrbit_zero,
        List.dropLast_singleton]
    | cons g'' gs' =>
      have hih := ih (List.cons_ne_nil g'' gs') htail
      rw [List.length_cons, Dynamics.bitboardOrbit_succ, hstep, hih,
        List.dropLast_cons_of_ne_nil (List.cons_ne_nil g'' gs')]

private theorem diffMask_eq_of_checkDiffDivisorsGo {orb : List ℕ} {ever p m k : ℕ}
    (h : checkDiffDivisorsGo orb ever p m = true)
    (hk1 : 1 ≤ k) (hkm : k ≤ m) (hkp : k < p) (hdvd : k ∣ p) :
    (ever &&& Dynamics.bitboardDiffMask orb k) = ever := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [checkDiffDivisorsGo_succ, Bool.and_eq_true] at h
    by_cases heq : k = m + 1
    · subst heq
      have h1 := h.1
      simp only [hkp, hdvd, and_self, ↓reduceIte, beq_iff_eq] at h1
      exact h1
    · exact ih h.2 (by omega)

/-- Finite-oscillator certificate from `checkOscillator`: if `checkOscillator W H p g0 gs = true`,
then `Dynamics.decodeBitboard W H g0` is a finite oscillator of `Dynamics.conwayLife` of exact
period `p`. -/
theorem isFiniteOscillator_decodeBitboard_of_check {W H p g0 : ℕ} {gs : List ℕ}
    (h : checkOscillator W H p g0 gs = true) :
    Dynamics.IsFiniteOscillator Dynamics.conwayLife (Dynamics.decodeBitboard W H g0) p := by
  rw [checkOscillator_def] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hW, hH⟩, ⟨hp, hg0⟩⟩, ⟨hlen, hlast⟩⟩, hchain⟩, hsub⟩
  have hper : Dynamics.safeBitboardIter (2 ^ W) (Dynamics.interiorMask W H) p (some g0) =
      some g0 := by
    rw [← hlen]
    conv_rhs => rw [← hlast]
    exact safeBitboardIter_eq_some_of_checkChain hchain
  refine Dynamics.isFiniteOscillator_decodeBitboard_of_safeBitboardIter hW hH hp hg0 hper
    fun q hq hdvd hfix ↦ ?_
  have hdiv_pos : 1 ≤ p / q := Nat.div_pos (Nat.le_of_dvd hp hdvd) hq.pos
  have hdiv_lt : p / q < p := Nat.div_lt_self hp hq.one_lt
  have hdiv_le : p / q ≤ gs.length := by omega
  have hdiv_dvd : p / q ∣ p := Nat.div_dvd_of_dvd hdvd
  have hiter := safeBitboardIter_getElem_of_checkChain hchain hdiv_le
  rw [hfix, Option.some.injEq] at hiter
  have hidx : p / q - 1 < gs.length := by omega
  obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p / q ≠ 0)
  have hget : (g0 :: gs)[p / q]'(Nat.lt_succ_of_le hdiv_le) = gs[p / q - 1] := by
    simp only [hk', List.getElem_cons_succ, Nat.succ_sub_one]
  have hne := ne_of_checkNoSubperiodGo hsub hidx (by omega) (by
    rwa [show 1 + (p / q - 1) = p / q by omega])
  exact hne (hget ▸ hiter.symm)

/-- Strict-volatility certificate from `checkStrictlyVolatile`: if
`checkStrictlyVolatile W H p g0 gs = true`, then `Dynamics.decodeBitboard W H g0` is a strictly
volatile finite oscillator of `Dynamics.conwayLife` of exact period `p`. -/
theorem isStrictlyVolatile_decodeBitboard_of_check {W H p g0 : ℕ} {gs : List ℕ}
    (h : checkStrictlyVolatile W H p g0 gs = true) :
    Dynamics.IsStrictlyVolatile Dynamics.conwayLife (Dynamics.decodeBitboard W H g0) p := by
  rw [checkStrictlyVolatile_def, Bool.and_eq_true] at h
  rcases h with ⟨hosc, hdiff⟩
  have hosc' : Dynamics.IsFiniteOscillator Dynamics.conwayLife (Dynamics.decodeBitboard W H g0) p :=
    isFiniteOscillator_decodeBitboard_of_check hosc
  rw [checkOscillator_def] at hosc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hosc
  rcases hosc with ⟨⟨⟨⟨⟨hW, hH⟩, ⟨hp, _⟩⟩, ⟨hlen, hlast⟩⟩, hchain⟩, _⟩
  have hper : Dynamics.safeBitboardIter (2 ^ W) (Dynamics.interiorMask W H) p (some g0) =
      some g0 := by
    rw [← hlen]
    conv_rhs => rw [← hlast]
    exact safeBitboardIter_eq_some_of_checkChain hchain
  have hne : gs ≠ [] := fun he ↦ by simp [he] at hlen; omega
  have horb : Dynamics.bitboardOrbit (2 ^ W) p g0 = g0 :: gs.dropLast := by
    rw [← hlen]
    exact bitboardOrbit_eq_of_checkChain hne hchain
  refine Dynamics.isStrictlyVolatile_decodeBitboard_of_check hW hH hosc' hper fun q hq hdvd ↦ ?_
  rw [horb]
  have hdiv_pos : 1 ≤ p / q := Nat.div_pos (Nat.le_of_dvd hp hdvd) hq.pos
  have hdiv_lt : p / q < p := Nat.div_lt_self hp hq.one_lt
  exact diffMask_eq_of_checkDiffDivisorsGo hdiff hdiv_pos (Nat.le_of_lt hdiv_lt) hdiv_lt
    (Nat.div_dvd_of_dvd hdvd)

/-- Negative strict-volatility certificate from a constant-live stator bit: if `checkOscillator`
succeeds for period `p ≥ 2` and bit `b < W * H` is set in every state of `g0 :: gs`, then
`Dynamics.decodeBitboard W H g0` is not strictly volatile of period `p`. -/
theorem not_isStrictlyVolatile_decodeBitboard_of_stator {W H p g0 : ℕ} {gs : List ℕ}
    (hosc : checkOscillator W H p g0 gs = true) (hp2 : 2 ≤ p) (b : ℕ) (hb : b < W * H)
    (hstator : (g0 :: gs).all (fun g ↦ (g &&& (1 <<< b)) != 0) = true) :
    ¬ Dynamics.IsStrictlyVolatile Dynamics.conwayLife (Dynamics.decodeBitboard W H g0) p := by
  have hfinOsc := isFiniteOscillator_decodeBitboard_of_check hosc
  rw [checkOscillator_def] at hosc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hosc
  rcases hosc with ⟨⟨⟨⟨⟨hW, hH⟩, ⟨hp, _⟩⟩, ⟨hlen, _⟩⟩, hchain⟩, _⟩
  intro ⟨_, hvol⟩
  let c : ℤ × ℤ := ((b % W : ℕ), (b / W : ℕ))
  have hc_mem : 0 ≤ c.1 ∧ c.1 < W ∧ 0 ≤ c.2 ∧ c.2 < H := by
    have hW0 : 0 < W := by omega
    have h1 : b % W < W := Nat.mod_lt b hW0
    have h2 : b / W < H := Nat.div_lt_of_lt_mul (Nat.mul_comm W H ▸ hb)
    refine ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr h1, Int.natCast_nonneg _, Int.ofNat_lt.mpr h2⟩
  have hc_idx : c.2.toNat * W + c.1.toNat = b := by
    dsimp only [c]
    rw [Int.toNat_natCast, Int.toNat_natCast, Nat.mul_comm, Nat.div_add_mod]
  have hbit_of_land : ∀ g : ℕ, ((g &&& (1 <<< b)) != 0) = true → g.testBit b = true := by
    intro g hg
    have hne : g &&& (1 <<< b) ≠ 0 := by simpa using hg
    cases htb : g.testBit b
    · exfalso; apply hne
      apply Nat.eq_of_testBit_eq; intro m
      rw [Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hm : b = m
      · subst hm; simp [htb]
      · simp [hm]
    · rfl
  have hbit_all : ∀ k : ℕ, (hk : k ≤ gs.length) →
      ((g0 :: gs)[k]'(Nat.lt_succ_of_le hk)).testBit b = true :=
    fun k hk ↦ hbit_of_land _ (List.all_eq_true.mp hstator _
      (List.getElem_mem (Nat.lt_succ_of_le hk)))
  have hstep_true : ∀ k : ℕ, k < p →
      (Dynamics.conwayLife^[k] (Dynamics.decodeBitboard W H g0)) c = true := by
    intro k hk
    have hk_le : k ≤ gs.length := by omega
    have hsafe := safeBitboardIter_getElem_of_checkChain hchain hk_le
    have hiter := Dynamics.conwayLife_iterate_of_safeBitboardIter hW hH hsafe
    rw [hiter, Dynamics.decodeBitboard_apply_of_mem hc_mem, hc_idx]
    exact hbit_all k hk_le
  have hmod : ∀ t : ℕ,
      Dynamics.conwayLife^[t] (Dynamics.decodeBitboard W H g0) =
        Dynamics.conwayLife^[t % p] (Dynamics.decodeBitboard W H g0) := by
    intro t
    conv_lhs => rw [← Nat.mod_add_div t p, Function.iterate_add_apply]
    rw [(hfinOsc.2.periodic.mul_const (t / p)).eq]
  have hall_true : ∀ t : ℕ,
      (Dynamics.conwayLife^[t] (Dynamics.decodeBitboard W H g0)) c = true := by
    intro t
    rw [hmod t]
    exact hstep_true (t % p) (Nat.mod_lt t hp)
  have hper1 : Function.Periodic
      (fun t ↦ (Dynamics.conwayLife^[t] (Dynamics.decodeBitboard W H g0)) c) 1 := by
    intro t
    dsimp only
    rw [hall_true (t + 1), hall_true t]
  have hle := (hvol c ⟨0, by simpa using hall_true 0⟩).le_of_periodic (by decide : 0 < 1) hper1
  omega

end Papers.arxiv_2312_02799
