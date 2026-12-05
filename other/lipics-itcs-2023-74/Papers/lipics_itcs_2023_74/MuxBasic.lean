module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ikenmeyer, Balagopal Komarath, and
   Nitin Saurabh, "Karchmer-Wigderson Games for Hazard-Free Computation", lipics-itcs-2023-74,
   DOI: https://doi.org/10.4230/LIPIcs.ITCS.2023.74. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_74.HazardFreeKW
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# The Multiplexer Function, Hazard Derivatives, and Prime Implicants

This module defines the multiplexer function `mux n : BooleanFunction (n + 2 ^ n)` and proves:
* **Proposition 1**: for every fixed `(s, x) ∈ {0, 1}^{n + 2^n}`, the hazard derivative
  `dMUX_n(s, x; ·)` has a monotone De Morgan formula of leaf size at most `(n + 1) * 2 ^ n`.
* **Proposition 14**: exact characterization and uniqueness of the prime implicants and prime
  implicates of `mux n` in bijection with `TernaryString n`.
* **Proposition 15**: inductive block structure of the hazard-free Karchmer-Wigderson game
  `KW_{MUX_n}^u` restricted to prime implicants and prime implicates.
-/

public section

namespace Papers.lipics_itcs_2023_74

open Cslib Cslib.Circuits Cslib.Communication

/-! ### Binary encoding and the Multiplexer function -/

/-- MSB-first binary value of a bit string `s : BitString n` in `Fin (2 ^ n)`. -/
@[expose] public def bin : {n : ℕ} → BitString n → Fin (2 ^ n)
  | 0, _ => ⟨0, by simp⟩
  | n + 1, s =>
    ⟨(if s 0 then 2 ^ n else 0) + (bin (Fin.tail s)).1, by
      have h := (bin (Fin.tail s)).isLt
      rw [pow_succ']
      split_ifs <;> omega⟩

/-- Inverse of `bin`: MSB-first `n`-bit binary representation of `j : Fin (2 ^ n)`. -/
@[expose] public def bitsOfFin : (n : ℕ) → Fin (2 ^ n) → BitString n
  | 0 => fun _ => Fin.elim0
  | n + 1 => fun j =>
    let half := 2 ^ n
    if hj : j.1 < half then
      Fin.cons false (bitsOfFin n ⟨j.1, hj⟩)
    else
      Fin.cons true (bitsOfFin n ⟨j.1 - half, by
        have hp : j.1 < 2 * 2 ^ n := (pow_succ' 2 n) ▸ j.isLt
        omega⟩)

public theorem bitsOfFin_succ_lt {n : ℕ} (j : Fin (2 ^ (n + 1))) (hj : j.1 < 2 ^ n) :
    bitsOfFin (n + 1) j = Fin.cons false (bitsOfFin n ⟨j.1, hj⟩) := by
  change (if hj' : j.1 < 2 ^ n then _ else _) = _
  simp [hj]

public theorem bitsOfFin_succ_ge {n : ℕ} (j : Fin (2 ^ (n + 1))) (hj : ¬j.1 < 2 ^ n) :
    bitsOfFin (n + 1) j = Fin.cons true (bitsOfFin n ⟨j.1 - 2 ^ n, by
      have _hp : j.1 < 2 * 2 ^ n := (pow_succ' 2 n) ▸ j.isLt
      omega⟩) := by
  change (if hj' : j.1 < 2 ^ n then _ else _) = _
  simp [hj]

public theorem bitsOfFin_succ_cast {n : ℕ} (j : Fin (2 ^ n))
    (hj : j.1 < 2 ^ (n + 1)) :
    bitsOfFin (n + 1) ⟨j.1, hj⟩ = Fin.cons false (bitsOfFin n j) := by
  have hlt : j.1 < 2 ^ n := j.isLt
  simpa using bitsOfFin_succ_lt ⟨j.1, hj⟩ hlt

public theorem bitsOfFin_succ_add {n : ℕ} (j : Fin (2 ^ n))
    (hj : 2 ^ n + j.1 < 2 ^ (n + 1)) :
    bitsOfFin (n + 1) ⟨2 ^ n + j.1, hj⟩ = Fin.cons true (bitsOfFin n j) := by
  have hge : ¬(2 ^ n + j.1 < 2 ^ n) := by omega
  have h := bitsOfFin_succ_ge ⟨2 ^ n + j.1, hj⟩ hge
  simpa using h

public theorem bin_bitsOfFin : (n : ℕ) → ∀ j : Fin (2 ^ n), bin (bitsOfFin n j) = j
  | 0, j => by ext; have hj := j.isLt; simp only [pow_zero] at hj; omega
  | n + 1, j => by
    ext
    by_cases hj : j.1 < 2 ^ n
    · rw [bitsOfFin_succ_lt j hj]
      simp [bin, Fin.tail_cons, bin_bitsOfFin n ⟨j.1, hj⟩]
    · rw [bitsOfFin_succ_ge j hj]
      have hp : j.1 < 2 * 2 ^ n := (pow_succ' 2 n) ▸ j.isLt
      have hsub := congrArg Fin.val (bin_bitsOfFin n ⟨j.1 - 2 ^ n, by omega⟩)
      dsimp only at hsub
      simp only [bin, Fin.cons_zero, Fin.tail_cons, ↓reduceIte]
      omega

public theorem bitsOfFin_bin : (n : ℕ) → ∀ s : BitString n, bitsOfFin n (bin s) = s
  | 0, s => funext fun i => i.elim0
  | n + 1, s => by
    have hlt := (bin (Fin.tail s)).isLt
    cases hs0 : s 0
    · have hval : (bin s).1 < 2 ^ n := by simp [bin, hs0, hlt]
      rw [bitsOfFin_succ_lt (bin s) hval]
      have hfin : (⟨(bin s).1, hval⟩ : Fin (2 ^ n)) = bin (Fin.tail s) := by
        ext; simp [bin, hs0]
      rw [hfin, bitsOfFin_bin n (Fin.tail s)]
      conv_rhs => rw [← Fin.cons_self_tail s, hs0]
    · have hge : ¬(bin s).1 < 2 ^ n := by simp [bin, hs0]
      rw [bitsOfFin_succ_ge (bin s) hge]
      have hp : (bin s).1 < 2 * 2 ^ n := (pow_succ' 2 n) ▸ (bin s).isLt
      have hfin : (⟨(bin s).1 - 2 ^ n, by omega⟩ : Fin (2 ^ n)) =
          bin (Fin.tail s) := by
        ext; simp [bin, hs0]
      rw [hfin, bitsOfFin_bin n (Fin.tail s)]
      conv_rhs => rw [← Fin.cons_self_tail s, hs0]

public theorem bin_inj {n : ℕ} {s t : BitString n} (h : bin s = bin t) : s = t := by
  have := congrArg (bitsOfFin n) h
  rwa [bitsOfFin_bin, bitsOfFin_bin] at this

public theorem bin_cons_false {n : ℕ} (s : BitString n) :
    (bin (Fin.cons false s)).1 = (bin s).1 := by
  simp [bin, Fin.tail_cons]

public theorem bin_cons_true {n : ℕ} (s : BitString n) :
    (bin (Fin.cons true s)).1 = 2 ^ n + (bin s).1 := by
  simp [bin, Fin.tail_cons]

public theorem bitsOfFin_zero (j : Fin (2 ^ 0)) : bitsOfFin 0 j = Fin.elim0 := rfl

public theorem bin_zero (s : BitString 0) : bin s = ⟨0, by simp⟩ := rfl

/-- Selector index embedding `Fin n → Fin (n + 2 ^ n)`. -/
@[expose] public def selIdx (n : ℕ) (i : Fin n) : Fin (n + 2 ^ n) :=
  ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n (2 ^ n))⟩

/-- Data index embedding `Fin (2 ^ n) → Fin (n + 2 ^ n)`. -/
@[expose] public def dataIdx (n : ℕ) (j : Fin (2 ^ n)) : Fin (n + 2 ^ n) :=
  ⟨n + j.1, Nat.add_lt_add_left j.isLt n⟩

public theorem selIdx_val (n : ℕ) (i : Fin n) : (selIdx n i).1 = i.1 := rfl

public theorem dataIdx_val (n : ℕ) (j : Fin (2 ^ n)) : (dataIdx n j).1 = n + j.1 := rfl

public theorem selIdx_injective (n : ℕ) : Function.Injective (selIdx n) :=
  fun _ _ h => Fin.ext (by simpa [selIdx] using Fin.val_eq_of_eq h)

public theorem dataIdx_injective (n : ℕ) : Function.Injective (dataIdx n) := by
  intro j₁ j₂ h
  have hv : n + j₁.1 = n + j₂.1 := Fin.val_eq_of_eq h
  exact Fin.ext (Nat.add_left_cancel hv)

public theorem selIdx_ne_dataIdx (n : ℕ) (i : Fin n) (j : Fin (2 ^ n)) :
    selIdx n i ≠ dataIdx n j := by
  intro h
  have := Fin.val_eq_of_eq h
  simp only [selIdx, dataIdx] at this
  have := i.isLt
  omega

/-- Extract selector bits of a binary or ternary string on `n + 2 ^ n` coordinates. -/
@[expose] public def selPart {α : Type*} {n : ℕ} (v : Fin (n + 2 ^ n) → α) : Fin n → α :=
  fun i => v (selIdx n i)

/-- Extract data bits of a binary or ternary string on `n + 2 ^ n` coordinates. -/
@[expose] public def dataPart {α : Type*} {n : ℕ} (v : Fin (n + 2 ^ n) → α) : Fin (2 ^ n) → α :=
  fun j => v (dataIdx n j)

public theorem selPart_apply {α : Type*} {n : ℕ} (v : Fin (n + 2 ^ n) → α) (i : Fin n) :
    selPart v i = v (selIdx n i) := rfl

public theorem dataPart_apply {α : Type*} {n : ℕ} (v : Fin (n + 2 ^ n) → α)
    (j : Fin (2 ^ n)) : dataPart v j = v (dataIdx n j) := rfl

/-- Combine selector and data parts into a string on `n + 2 ^ n` coordinates. -/
@[expose] public def joinMux {α : Type*} (n : ℕ) (s : Fin n → α) (x : Fin (2 ^ n) → α) :
    Fin (n + 2 ^ n) → α :=
  fun k => if hk : k.1 < n then s ⟨k.1, hk⟩ else x ⟨k.1 - n, by have := k.isLt; omega⟩

public theorem joinMux_apply_lt {α : Type*} (n : ℕ) (s : Fin n → α) (x : Fin (2 ^ n) → α)
    (k : Fin (n + 2 ^ n)) (hk : k.1 < n) :
    joinMux n s x k = s ⟨k.1, hk⟩ := by
  simp [joinMux, hk]

public theorem joinMux_apply_ge {α : Type*} (n : ℕ) (s : Fin n → α) (x : Fin (2 ^ n) → α)
    (k : Fin (n + 2 ^ n)) (hk : ¬k.1 < n) :
    joinMux n s x k = x ⟨k.1 - n, by have := k.isLt; omega⟩ := by
  simp [joinMux, hk]

@[simp] public theorem joinMux_selIdx {α : Type*} (n : ℕ) (s : Fin n → α) (x : Fin (2 ^ n) → α)
    (i : Fin n) : joinMux n s x (selIdx n i) = s i := by
  simp [joinMux, selIdx]

@[simp] public theorem joinMux_dataIdx {α : Type*} (n : ℕ) (s : Fin n → α) (x : Fin (2 ^ n) → α)
    (j : Fin (2 ^ n)) : joinMux n s x (dataIdx n j) = x j := by
  have h : ¬(n + j.1 < n) := by omega
  simp [joinMux, dataIdx, h]

@[simp] public theorem selPart_joinMux {α : Type*} (n : ℕ) (s : Fin n → α) (x : Fin (2 ^ n) → α) :
    selPart (joinMux n s x) = s := by
  ext i
  simp [selPart, joinMux, selIdx]

@[simp] public theorem dataPart_joinMux {α : Type*} (n : ℕ) (s : Fin n → α) (x : Fin (2 ^ n) → α) :
    dataPart (joinMux n s x) = x := by
  ext j
  have h : ¬(n + j.1 < n) := by omega
  simp [dataPart, joinMux, dataIdx, h]

public theorem joinMux_selPart_dataPart {α : Type*} (n : ℕ) (v : Fin (n + 2 ^ n) → α) :
    joinMux n (selPart v) (dataPart v) = v := by
  ext k
  simp only [joinMux, selPart, dataPart, selIdx, dataIdx]
  split_ifs with h
  · rfl
  · congr 1; ext; dsimp; omega

public theorem isResolution_joinMux_iff {n : ℕ} (σ : TernaryString n) (τ : TernaryString (2 ^ n))
    (s : BitString n) (x : BitString (2 ^ n)) :
    IsResolution (joinMux n σ τ) (joinMux n s x) ↔ IsResolution σ s ∧ IsResolution τ x := by
  constructor
  · intro h
    refine ⟨fun i b hb => ?_, fun j b hb => ?_⟩
    · have := h (selIdx n i) b (by simpa [joinMux, selIdx] using hb)
      simpa [joinMux, selIdx] using this
    · have hn : ¬(n + j.1 < n) := by omega
      have := h (dataIdx n j) b (by simpa [joinMux, dataIdx, hn] using hb)
      simpa [joinMux, dataIdx, hn] using this
  · rintro ⟨hs, hx⟩ k b hk
    simp only [joinMux] at hk ⊢
    split_ifs at hk ⊢ with h
    · exact hs ⟨k.1, h⟩ b hk
    · exact hx ⟨k.1 - n, by omega⟩ b hk

/-- **The Multiplexer function** `MUX_n : {0, 1}^{n + 2^n} → {0, 1}`, defined by
`MUX_n(s, x) = x_{bin(s)}`. -/
@[expose] public def mux (n : ℕ) : BooleanFunction (n + 2 ^ n) :=
  fun v => dataPart v (bin (selPart v))

public theorem mux_apply {n : ℕ} (v : BitString (n + 2 ^ n)) :
    mux n v = dataPart v (bin (selPart v)) := rfl

@[simp] public theorem mux_joinMux {n : ℕ} (s : BitString n) (x : BitString (2 ^ n)) :
    mux n (joinMux n s x) = x (bin s) := by
  simp [mux]

/-! ### Section 3: Hazard-Derivatives and Proposition 1 (The Monotone Barrier) -/

/-- The ternary string `x ⊕ u · y`, which equals `x_i` when `y_i = 0` and `u` when `y_i = 1`. -/
@[expose] public def xorU {n : ℕ} (x y : BitString n) : TernaryString n :=
  fun i => if y i then none else some (x i)

/-- The hazard derivative `df(x; y)` evaluates to `true` iff `f̃(x ⊕ u · y) = u`. -/
@[expose] public noncomputable def hazardDeriv {n : ℕ} (f : BooleanFunction n)
    (x y : BitString n) : Bool :=
  decide (hazardFreeExt f (xorU x y) = none)

public theorem isResolution_xorU_iff {n : ℕ} (x y a : BitString n) :
    IsResolution (xorU x y) a ↔ ∀ i : Fin n, a i ≠ x i → y i = true := by
  constructor
  · intro h i hne
    by_contra hy
    have hyf : y i = false := Bool.eq_false_iff.mpr hy
    exact hne (h i (x i) (by simp [xorU, hyf]))
  · intro h i b hb
    by_cases hy : y i
    · simp [xorU, hy] at hb
    · simp only [xorU, hy, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hb
      subst hb
      by_contra hne
      exact hy (h i hne)

public theorem hazardDeriv_mux_iff {n : ℕ} (s₀ : BitString n) (x₀ : BitString (2 ^ n))
    (t : BitString n) (y : BitString (2 ^ n)) :
    hazardDeriv (mux n) (joinMux n s₀ x₀) (joinMux n t y) = true ↔
      ∃ j : Fin (2 ^ n),
        (∀ i : Fin n, bitsOfFin n j i ≠ s₀ i → t i = true) ∧
        (x₀ j ≠ x₀ (bin s₀) ∨ y j = true) := by
  simp only [hazardDeriv, decide_eq_true_eq]
  have hxor : xorU (joinMux n s₀ x₀) (joinMux n t y) = joinMux n (xorU s₀ t) (xorU x₀ y) := by
    ext k
    simp only [xorU, joinMux]
    split_ifs <;> rfl
  rw [hxor, hazardFreeExt_eq_none_iff]
  constructor
  · rintro ⟨⟨a, ha, hat⟩, ⟨b, hb, hbf⟩⟩
    rw [← joinMux_selPart_dataPart n a, isResolution_joinMux_iff] at ha
    rw [← joinMux_selPart_dataPart n b, isResolution_joinMux_iff] at hb
    rw [← joinMux_selPart_dataPart n a, mux_joinMux] at hat
    rw [← joinMux_selPart_dataPart n b, mux_joinMux] at hbf
    have hsa := (isResolution_xorU_iff s₀ t (selPart a)).mp ha.1
    have hsb := (isResolution_xorU_iff s₀ t (selPart b)).mp hb.1
    have hxa := (isResolution_xorU_iff x₀ y (dataPart a)).mp ha.2
    have hxb := (isResolution_xorU_iff x₀ y (dataPart b)).mp hb.2
    by_cases hya : y (bin (selPart a)) = true
    · refine ⟨bin (selPart a), ?_, Or.inr hya⟩
      simpa [bitsOfFin_bin] using hsa
    · by_cases hyb : y (bin (selPart b)) = true
      · refine ⟨bin (selPart b), ?_, Or.inr hyb⟩
        simpa [bitsOfFin_bin] using hsb
      · have hxa_eq : dataPart a (bin (selPart a)) = x₀ (bin (selPart a)) := by
          by_contra hne
          exact hya (hxa (bin (selPart a)) hne)
        have hxb_eq : dataPart b (bin (selPart b)) = x₀ (bin (selPart b)) := by
          by_contra hne
          exact hyb (hxb (bin (selPart b)) hne)
        rw [hxa_eq] at hat
        rw [hxb_eq] at hbf
        by_cases hdiff : x₀ (bin (selPart a)) ≠ x₀ (bin s₀)
        · refine ⟨bin (selPart a), ?_, Or.inl hdiff⟩
          simpa [bitsOfFin_bin] using hsa
        · have heq : x₀ (bin (selPart a)) = x₀ (bin s₀) := not_not.mp hdiff
          refine ⟨bin (selPart b), ?_, Or.inl ?_⟩
          · simpa [bitsOfFin_bin] using hsb
          · rw [← heq, hat, hbf]; decide
  · rintro ⟨j, hj, hcond⟩
    have hsj : IsResolution (xorU s₀ t) (bitsOfFin n j) :=
      (isResolution_xorU_iff s₀ t (bitsOfFin n j)).mpr hj
    have hs₀ : IsResolution (xorU s₀ t) s₀ :=
      (isResolution_xorU_iff s₀ t s₀).mpr fun _ h => absurd rfl h
    have hx₀ : IsResolution (xorU x₀ y) x₀ :=
      (isResolution_xorU_iff x₀ y x₀).mpr fun _ h => absurd rfl h
    rcases hcond with hdiff | hyj
    · cases hxval : x₀ (bin s₀) with
      | true =>
        refine ⟨⟨joinMux n s₀ x₀, (isResolution_joinMux_iff ..).mpr ⟨hs₀, hx₀⟩,
          by simp [hxval]⟩,
          ⟨joinMux n (bitsOfFin n j) x₀, (isResolution_joinMux_iff ..).mpr ⟨hsj, hx₀⟩, ?_⟩⟩
        rw [mux_joinMux, bin_bitsOfFin]
        exact Bool.eq_false_of_not_eq_true (hxval ▸ hdiff)
      | false =>
        refine ⟨⟨joinMux n (bitsOfFin n j) x₀, (isResolution_joinMux_iff ..).mpr ⟨hsj, hx₀⟩, ?_⟩,
          ⟨joinMux n s₀ x₀, (isResolution_joinMux_iff ..).mpr ⟨hs₀, hx₀⟩,
            by simp [hxval]⟩⟩
        rw [mux_joinMux, bin_bitsOfFin]
        exact Bool.eq_true_of_not_eq_false (hxval ▸ hdiff)
    · have hxt : IsResolution (xorU x₀ y) (Function.update x₀ j true) :=
        (isResolution_xorU_iff x₀ y _).mpr fun k hk => by
          by_cases hkj : k = j
          · subst hkj; exact hyj
          · simp [hkj] at hk
      have hxf : IsResolution (xorU x₀ y) (Function.update x₀ j false) :=
        (isResolution_xorU_iff x₀ y _).mpr fun k hk => by
          by_cases hkj : k = j
          · subst hkj; exact hyj
          · simp [hkj] at hk
      refine ⟨⟨joinMux n (bitsOfFin n j) (Function.update x₀ j true),
          (isResolution_joinMux_iff ..).mpr ⟨hsj, hxt⟩, by simp [bin_bitsOfFin]⟩,
        ⟨joinMux n (bitsOfFin n j) (Function.update x₀ j false),
          (isResolution_joinMux_iff ..).mpr ⟨hsj, hxf⟩, by simp [bin_bitsOfFin]⟩⟩

/-- Helper: balanced monotone conjunction of a list of variables, or `const true` if empty. -/
private def monAndList {m : ℕ} : List (Formula Monotone.signature m) → Formula Monotone.signature m
  | [] => Monotone.const true
  | [F] => F
  | F :: G :: rest => Monotone.and F (monAndList (G :: rest))

private theorem eval_monAndList {m : ℕ} (l : List (Formula Monotone.signature m))
    (w : BitString m) :
    (monAndList l).eval Monotone.interpretation w =
      l.all fun F => F.eval Monotone.interpretation w := by
  match l with
  | [] => rfl
  | [F] => simp [monAndList]
  | F :: G :: rest =>
    have ih := eval_monAndList (G :: rest) w
    simp [monAndList, ih]

private theorem monotoneLeafCount_monAndList {m : ℕ}
    (l : List (Formula Monotone.signature m))
    (hl : ∀ F ∈ l, monotoneLeafCount F = 1) :
    monotoneLeafCount (monAndList l) ≤ max l.length 1 := by
  match l with
  | [] => simp [monAndList]
  | [F] =>
    have := hl F (by simp)
    simp [monAndList, this]
  | F :: G :: rest =>
    have hF := hl F (by simp)
    have ih := monotoneLeafCount_monAndList (G :: rest) fun H hH => hl H (by simp [hH])
    simp only [monAndList, monotoneLeafCount_and, List.length_cons] at ih ⊢
    omega

/-- Helper: monotone disjunction of a list of formulas. -/
private def monOrList {m : ℕ} : List (Formula Monotone.signature m) → Formula Monotone.signature m
  | [] => Monotone.const false
  | [F] => F
  | F :: G :: rest => Monotone.or F (monOrList (G :: rest))

private theorem eval_monOrList {m : ℕ} (l : List (Formula Monotone.signature m))
    (w : BitString m) :
    (monOrList l).eval Monotone.interpretation w =
      l.any fun F => F.eval Monotone.interpretation w := by
  match l with
  | [] => rfl
  | [F] => simp [monOrList]
  | F :: G :: rest =>
    have ih := eval_monOrList (G :: rest) w
    simp [monOrList, ih]

private theorem monotoneLeafCount_monOrList {m : ℕ}
    (l : List (Formula Monotone.signature m))
    (hl : l ≠ []) (k : ℕ) (hk : ∀ F ∈ l, monotoneLeafCount F ≤ k) :
    monotoneLeafCount (monOrList l) ≤ l.length * k := by
  match l with
  | [] => exact absurd rfl hl
  | [F] =>
    have := hk F (by simp)
    simpa [monOrList] using this
  | F :: G :: rest =>
    have hF := hk F (by simp)
    have ih := monotoneLeafCount_monOrList (G :: rest) (by simp) k fun H hH => hk H (by simp [hH])
    simp only [monOrList, monotoneLeafCount_or, List.length_cons, Nat.succ_mul] at ih ⊢
    omega

/-- **Proposition 1 (The Monotone Barrier)**: For any fixed `(s, x) ∈ {0, 1}^{n + 2^n}`, the
hazard derivative `dMUX_n(s, x; t, y)` has a monotone De Morgan formula of leaf size at most
`(n + 1) * 2 ^ n`. -/
public theorem prop1_dMux_monotone_formula_size (n : ℕ) (v₀ : BitString (n + 2 ^ n)) :
    ∃ F : Formula Monotone.signature (n + 2 ^ n),
      F.Computes Monotone.interpretation (hazardDeriv (mux n) v₀) ∧
      monotoneLeafCount F ≤ (n + 1) * 2 ^ n := by
  classical
  let s₀ := selPart v₀
  let x₀ := dataPart v₀
  let selLits : Fin (2 ^ n) → List (Formula Monotone.signature (n + 2 ^ n)) := fun j =>
    ((Finset.univ.filter fun i : Fin n => bitsOfFin n j i ≠ s₀ i).toList).map
      (fun i => Formula.input (selIdx n i))
  let term : Fin (2 ^ n) → Formula Monotone.signature (n + 2 ^ n) := fun j =>
    if x₀ j ≠ x₀ (bin s₀) then
      monAndList (selLits j)
    else if (selLits j).isEmpty then
      Formula.input (dataIdx n j)
    else
      Monotone.and (Formula.input (dataIdx n j)) (monAndList (selLits j))
  let terms : List (Formula Monotone.signature (n + 2 ^ n)) :=
    (List.finRange (2 ^ n)).map term
  refine ⟨monOrList terms, fun w => ?_, ?_⟩
  · rw [← joinMux_selPart_dataPart n v₀, ← joinMux_selPart_dataPart n w]
    change (monOrList terms).eval Monotone.interpretation (joinMux n (selPart w) (dataPart w)) =
      hazardDeriv (mux n) (joinMux n s₀ x₀) (joinMux n (selPart w) (dataPart w))
    rw [eval_monOrList]
    apply Bool.eq_iff_iff.mpr
    rw [hazardDeriv_mux_iff]
    simp only [List.any_eq_true, List.mem_map, List.mem_finRange, true_and, terms]
    have hselLits : ∀ j : Fin (2 ^ n),
        (monAndList (selLits j)).eval Monotone.interpretation (joinMux n (selPart w) (dataPart w)) =
          true ↔ ∀ i : Fin n, bitsOfFin n j i ≠ s₀ i → selPart w i = true := by
      intro j
      rw [eval_monAndList, List.all_eq_true]
      simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and,
        selLits]
      constructor
      · intro h i hi
        have := h (Formula.input (selIdx n i)) ⟨i, hi, rfl⟩
        simpa [Formula.eval_input, selPart, joinMux, selIdx] using this
      · rintro h _ ⟨i, hi, rfl⟩
        simpa [Formula.eval_input, selPart, joinMux, selIdx] using h i hi
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, hj⟩
      refine ⟨j, ?_, ?_⟩
      · simp only [term] at hj
        split_ifs at hj with hdiff hemp
        · exact (hselLits j).mp hj
        · intro i hi
          have hmem : Formula.input (selIdx n i) ∈ selLits j :=
            List.mem_map.mpr ⟨i, Finset.mem_toList.mpr (by simpa using hi), rfl⟩
          rw [List.isEmpty_iff] at hemp
          simp [hemp] at hmem
        · simp only [Monotone.eval_and, Bool.and_eq_true] at hj
          exact (hselLits j).mp hj.2
      · simp only [term] at hj
        split_ifs at hj with hdiff hemp
        · exact Or.inl hdiff
        · right
          simpa [Formula.eval_input, dataPart, joinMux, dataIdx] using hj
        · right
          simp only [Monotone.eval_and, Bool.and_eq_true] at hj
          simpa [Formula.eval_input, dataPart, joinMux, dataIdx] using hj.1
    · rintro ⟨j, hj, hcond⟩
      refine ⟨term j, ⟨j, rfl⟩, ?_⟩
      simp only [term]
      split_ifs with hdiff hemp
      · exact (hselLits j).mpr hj
      · rcases hcond with h1 | h2
        · exact absurd h1 hdiff
        · simpa [Formula.eval_input, dataPart, joinMux, dataIdx] using h2
      · rcases hcond with h1 | h2
        · exact absurd h1 hdiff
        · simp only [Monotone.eval_and, Bool.and_eq_true]
          exact ⟨by simpa [Formula.eval_input, dataPart, joinMux, dataIdx] using h2,
            (hselLits j).mpr hj⟩
  · have hlen_terms : terms.length = 2 ^ n := by simp [terms]
    have hne_terms : terms ≠ [] := by
      intro h
      have := congrArg List.length h
      simp [hlen_terms] at this
    have hleaf_sel : ∀ j : Fin (2 ^ n), monotoneLeafCount (monAndList (selLits j)) ≤ max n 1 := by
      intro j
      have hle : (selLits j).length ≤ n := by
        simpa [selLits] using
          (Finset.card_filter_le (Finset.univ : Finset (Fin n)) _).trans_eq (by simp)
      refine (monotoneLeafCount_monAndList (selLits j) ?_).trans (by omega)
      intro F hF
      rcases List.mem_map.mp hF with ⟨i, _, rfl⟩
      rfl
    have hbound : ∀ F ∈ terms, monotoneLeafCount F ≤ n + 1 := by
      intro F hF
      rcases List.mem_map.mp hF with ⟨j, _, rfl⟩
      simp only [term]
      split_ifs with hdiff hemp
      · exact (hleaf_sel j).trans (by omega)
      · simp
      · have hle : (selLits j).length ≤ n := by
          simpa [selLits] using
            (Finset.card_filter_le (Finset.univ : Finset (Fin n)) _).trans_eq (by simp)
        have hm := monotoneLeafCount_monAndList (selLits j) fun F hF => by
          rcases List.mem_map.mp hF with ⟨i, _, rfl⟩; rfl
        have hpos : 1 ≤ (selLits j).length := by
          cases h : selLits j with
          | nil => simp [h] at hemp
          | cons _ _ => simp
        simp only [monotoneLeafCount_and, monotoneLeafCount_input]
        omega
    calc
      monotoneLeafCount (monOrList terms) ≤ terms.length * (n + 1) :=
        monotoneLeafCount_monOrList terms hne_terms (n + 1) hbound
      _ = (n + 1) * 2 ^ n := by rw [hlen_terms, Nat.mul_comm]

/-! ### Proposition 14: Prime Implicants and Prime Implicates of `MUX_n` -/

/-- The unique prime implicant of `mux n` extending selector ternary string `σ`. -/
@[expose] public noncomputable def muxPrimeImp {n : ℕ} (σ : TernaryString n) :
    TernaryString (n + 2 ^ n) :=
  joinMux n σ (fun j =>
    @ite _ (IsResolution σ (bitsOfFin n j)) (Classical.propDecidable _) (some true) none)

/-- The unique prime implicate of `mux n` extending selector ternary string `σ`. -/
@[expose] public noncomputable def muxPrimeImp0 {n : ℕ} (σ : TernaryString n) :
    TernaryString (n + 2 ^ n) :=
  joinMux n σ (fun j =>
    @ite _ (IsResolution σ (bitsOfFin n j)) (Classical.propDecidable _) (some false) none)

@[simp] public theorem selPart_muxPrimeImp {n : ℕ} (σ : TernaryString n) :
    selPart (muxPrimeImp σ) = σ :=
  selPart_joinMux n σ _

@[simp] public theorem selPart_muxPrimeImp0 {n : ℕ} (σ : TernaryString n) :
    selPart (muxPrimeImp0 σ) = σ :=
  selPart_joinMux n σ _

@[simp] public theorem muxPrimeImp_selIdx {n : ℕ} (σ : TernaryString n) (i : Fin n) :
    muxPrimeImp σ (selIdx n i) = σ i :=
  joinMux_selIdx n σ _ i

@[simp] public theorem muxPrimeImp0_selIdx {n : ℕ} (σ : TernaryString n) (i : Fin n) :
    muxPrimeImp0 σ (selIdx n i) = σ i :=
  joinMux_selIdx n σ _ i

public theorem dataPart_muxPrimeImp {n : ℕ} (σ : TernaryString n) (j : Fin (2 ^ n))
    [Decidable (IsResolution σ (bitsOfFin n j))] :
    dataPart (muxPrimeImp σ) j = if IsResolution σ (bitsOfFin n j) then some true else none := by
  classical
  rw [muxPrimeImp, dataPart_joinMux]
  by_cases h : IsResolution σ (bitsOfFin n j) <;> simp [h]

public theorem dataPart_muxPrimeImp0 {n : ℕ} (σ : TernaryString n) (j : Fin (2 ^ n))
    [Decidable (IsResolution σ (bitsOfFin n j))] :
    dataPart (muxPrimeImp0 σ) j = if IsResolution σ (bitsOfFin n j) then some false else none := by
  classical
  rw [muxPrimeImp0, dataPart_joinMux]
  by_cases h : IsResolution σ (bitsOfFin n j) <;> simp [h]

public theorem muxPrimeImp_dataIdx {n : ℕ} (σ : TernaryString n) (j : Fin (2 ^ n))
    [Decidable (IsResolution σ (bitsOfFin n j))] :
    muxPrimeImp σ (dataIdx n j) =
      if IsResolution σ (bitsOfFin n j) then some true else none :=
  dataPart_muxPrimeImp σ j

public theorem muxPrimeImp0_dataIdx {n : ℕ} (σ : TernaryString n) (j : Fin (2 ^ n))
    [Decidable (IsResolution σ (bitsOfFin n j))] :
    muxPrimeImp0 σ (dataIdx n j) =
      if IsResolution σ (bitsOfFin n j) then some false else none :=
  dataPart_muxPrimeImp0 σ j

public theorem isImplicant_muxPrimeImp {n : ℕ} (σ : TernaryString n) :
    IsImplicant (mux n) (muxPrimeImp σ) := by
  rw [isImplicant_iff, hazardFreeExt_eq_some_iff]
  intro v hv
  rw [← joinMux_selPart_dataPart n v] at hv ⊢
  rw [muxPrimeImp, isResolution_joinMux_iff] at hv
  rw [mux_joinMux]
  have hres : IsResolution σ (bitsOfFin n (bin (selPart v))) := by
    rw [bitsOfFin_bin]
    exact hv.1
  exact hv.2 (bin (selPart v)) true (by simp [hres])

public theorem isImplicate_muxPrimeImp0 {n : ℕ} (σ : TernaryString n) :
    IsImplicate (mux n) (muxPrimeImp0 σ) := by
  rw [isImplicate_iff, hazardFreeExt_eq_some_iff]
  intro v hv
  rw [← joinMux_selPart_dataPart n v] at hv ⊢
  rw [muxPrimeImp0, isResolution_joinMux_iff] at hv
  rw [mux_joinMux]
  have hres : IsResolution σ (bitsOfFin n (bin (selPart v))) := by
    rw [bitsOfFin_bin]
    exact hv.1
  exact hv.2 (bin (selPart v)) false (by simp [hres])

public theorem muxPrimeImp_instabLe_of_isImplicant {n : ℕ} {γ : TernaryString (n + 2 ^ n)}
    (hγ : IsImplicant (mux n) γ) :
    InstabLe (muxPrimeImp (selPart γ)) γ := by
  intro k b hk
  rw [← joinMux_selPart_dataPart n γ]
  simp only [muxPrimeImp, joinMux] at hk ⊢
  by_cases h : k.1 < n
  · simp only [h, ↓reduceDIte] at hk ⊢
    exact hk
  · simp only [h, ↓reduceDIte] at hk ⊢
    split_ifs at hk with hres
    · cases hk
      let j : Fin (2 ^ n) := ⟨k.1 - n, by omega⟩
      let s : BitString n := bitsOfFin n j
      have hres_s : IsResolution (selPart γ) s := hres
      let x : BitString (2 ^ n) := fun j' =>
        if j' = j then (dataPart γ j).getD false else (dataPart γ j').getD true
      have hres_x : IsResolution (dataPart γ) x := by
        intro j' c hc
        by_cases hj' : j' = j
        · subst hj'; simp [x, hc]
        · simp [x, hj', hc]
      have hres_v : IsResolution γ (joinMux n s x) := by
        rw [← joinMux_selPart_dataPart n γ, isResolution_joinMux_iff]
        exact ⟨hres_s, hres_x⟩
      have hmux := (hazardFreeExt_eq_some_iff (mux n) γ true).mp hγ (joinMux n s x) hres_v
      rw [mux_joinMux, bin_bitsOfFin] at hmux
      have hx_eq : x j = true := hmux
      simp only [x, ↓reduceIte] at hx_eq
      cases hdj : dataPart γ j with
      | none =>
        exfalso
        let x' : BitString (2 ^ n) := Function.update x j false
        have hres_x' : IsResolution (dataPart γ) x' := by
          intro j' c hc
          by_cases hj' : j' = j
          · subst hj'; rw [hdj] at hc; cases hc
          · simp [x', hj', hres_x j' c hc]
        have hres_v' : IsResolution γ (joinMux n s x') := by
          rw [← joinMux_selPart_dataPart n γ, isResolution_joinMux_iff]
          exact ⟨hres_s, hres_x'⟩
        have hmux' := (hazardFreeExt_eq_some_iff (mux n) γ true).mp hγ (joinMux n s x') hres_v'
        rw [mux_joinMux, bin_bitsOfFin] at hmux'
        simp [x'] at hmux'
      | some c =>
        rw [hdj] at hx_eq
        simp only [Option.getD_some] at hx_eq
        subst hx_eq
        rfl

public theorem muxPrimeImp0_instabLe_of_isImplicate {n : ℕ} {γ : TernaryString (n + 2 ^ n)}
    (hγ : IsImplicate (mux n) γ) :
    InstabLe (muxPrimeImp0 (selPart γ)) γ := by
  intro k b hk
  rw [← joinMux_selPart_dataPart n γ]
  simp only [muxPrimeImp0, joinMux] at hk ⊢
  by_cases h : k.1 < n
  · simp only [h, ↓reduceDIte] at hk ⊢
    exact hk
  · simp only [h, ↓reduceDIte] at hk ⊢
    split_ifs at hk with hres
    · cases hk
      let j : Fin (2 ^ n) := ⟨k.1 - n, by omega⟩
      let s : BitString n := bitsOfFin n j
      have hres_s : IsResolution (selPart γ) s := hres
      let x : BitString (2 ^ n) := fun j' =>
        if j' = j then (dataPart γ j).getD true else (dataPart γ j').getD false
      have hres_x : IsResolution (dataPart γ) x := by
        intro j' c hc
        by_cases hj' : j' = j
        · subst hj'; simp [x, hc]
        · simp [x, hj', hc]
      have hres_v : IsResolution γ (joinMux n s x) := by
        rw [← joinMux_selPart_dataPart n γ, isResolution_joinMux_iff]
        exact ⟨hres_s, hres_x⟩
      have hmux := (hazardFreeExt_eq_some_iff (mux n) γ false).mp hγ (joinMux n s x) hres_v
      rw [mux_joinMux, bin_bitsOfFin] at hmux
      have hx_eq : x j = false := hmux
      simp only [x, ↓reduceIte] at hx_eq
      cases hdj : dataPart γ j with
      | none =>
        exfalso
        let x' : BitString (2 ^ n) := Function.update x j true
        have hres_x' : IsResolution (dataPart γ) x' := by
          intro j' c hc
          by_cases hj' : j' = j
          · subst hj'; rw [hdj] at hc; cases hc
          · simp [x', hj', hres_x j' c hc]
        have hres_v' : IsResolution γ (joinMux n s x') := by
          rw [← joinMux_selPart_dataPart n γ, isResolution_joinMux_iff]
          exact ⟨hres_s, hres_x'⟩
        have hmux' := (hazardFreeExt_eq_some_iff (mux n) γ false).mp hγ (joinMux n s x') hres_v'
        rw [mux_joinMux, bin_bitsOfFin] at hmux'
        simp [x'] at hmux'
      | some c =>
        rw [hdj] at hx_eq
        simp only [Option.getD_some] at hx_eq
        subst hx_eq
        rfl

public theorem isPrimeImplicant_muxPrimeImp {n : ℕ} (σ : TernaryString n) :
    IsPrimeImplicant (mux n) (muxPrimeImp σ) := by
  refine ⟨isImplicant_muxPrimeImp σ, fun α' hα' hle => ?_⟩
  have h1 := muxPrimeImp_instabLe_of_isImplicant hα'
  have hsel : selPart α' = σ := by
    funext i
    cases hσ : σ i with
    | none =>
      cases hαi : selPart α' i with
      | none => rfl
      | some b =>
        have := hle (selIdx n i) b (by simpa [selPart, selIdx] using hαi)
        simp [muxPrimeImp, joinMux, selIdx, hσ] at this
    | some b =>
      by_contra hne
      have hαi : selPart α' i = none := by
        cases hα : selPart α' i with
        | none => rfl
        | some c =>
          have := hle (selIdx n i) c (by simpa [selPart, selIdx] using hα)
          simp only [muxPrimeImp, joinMux, selIdx, Fin.isLt, ↓reduceDIte, Fin.eta] at this
          rw [hσ] at this
          cases this
          exact absurd hα hne
      let s : BitString n := Function.update (defaultResolution σ) i (!b)
      have hres_α' : IsResolution (selPart α') s := by
        intro k c hc
        by_cases hki : k = i
        · subst hki; rw [hαi] at hc; cases hc
        · simp only [s, Function.update_of_ne hki]
          have hc' := hle (selIdx n k) c (by simpa [selPart, selIdx] using hc)
          simp only [muxPrimeImp, joinMux, selIdx, Fin.isLt, ↓reduceDIte, Fin.eta] at hc'
          exact isResolution_defaultResolution σ k c hc'
      have hnot : ¬IsResolution σ s := by
        intro hs
        have := hs i b hσ
        simp [s] at this
      let j : Fin (2 ^ n) := bin s
      have hdata : dataPart (muxPrimeImp σ) j = none := by
        simp [muxPrimeImp, j, bitsOfFin_bin, hnot]
      have hdata' : dataPart α' j = none := by
        cases hd : dataPart α' j with
        | none => rfl
        | some c =>
          have := hle (dataIdx n j) c (by simpa [dataPart, dataIdx] using hd)
          change dataPart (muxPrimeImp σ) j = some c at this
          rw [hdata] at this
          cases this
      let x : BitString (2 ^ n) := Function.update (defaultResolution (dataPart α')) j false
      have hres_x : IsResolution (dataPart α') x := by
        intro j' c hc
        by_cases hj' : j' = j
        · subst hj'; rw [hdata'] at hc; cases hc
        · simp [x, hj', isResolution_defaultResolution (dataPart α') j' c hc]
      have hres_v : IsResolution α' (joinMux n s x) := by
        rw [← joinMux_selPart_dataPart n α', isResolution_joinMux_iff]
        exact ⟨hres_α', hres_x⟩
      have hmux := (hazardFreeExt_eq_some_iff (mux n) α' true).mp hα' (joinMux n s x) hres_v
      rw [mux_joinMux] at hmux
      simp [x, j] at hmux
  rw [hsel] at h1
  exact instabLe_antisymm hle h1

public theorem isPrimeImplicate_muxPrimeImp0 {n : ℕ} (σ : TernaryString n) :
    IsPrimeImplicate (mux n) (muxPrimeImp0 σ) := by
  refine ⟨isImplicate_muxPrimeImp0 σ, fun β' hβ' hle => ?_⟩
  have h1 := muxPrimeImp0_instabLe_of_isImplicate hβ'
  have hsel : selPart β' = σ := by
    funext i
    cases hσ : σ i with
    | none =>
      cases hβi : selPart β' i with
      | none => rfl
      | some b =>
        have := hle (selIdx n i) b (by simpa [selPart, selIdx] using hβi)
        simp [muxPrimeImp0, joinMux, selIdx, hσ] at this
    | some b =>
      by_contra hne
      have hβi : selPart β' i = none := by
        cases hβ : selPart β' i with
        | none => rfl
        | some c =>
          have := hle (selIdx n i) c (by simpa [selPart, selIdx] using hβ)
          simp only [muxPrimeImp0, joinMux, selIdx, Fin.isLt, ↓reduceDIte, Fin.eta] at this
          rw [hσ] at this
          cases this
          exact absurd hβ hne
      let s : BitString n := Function.update (defaultResolution σ) i (!b)
      have hres_β' : IsResolution (selPart β') s := by
        intro k c hc
        by_cases hki : k = i
        · subst hki; rw [hβi] at hc; cases hc
        · simp only [s, Function.update_of_ne hki]
          have hc' := hle (selIdx n k) c (by simpa [selPart, selIdx] using hc)
          simp only [muxPrimeImp0, joinMux, selIdx, Fin.isLt, ↓reduceDIte, Fin.eta] at hc'
          exact isResolution_defaultResolution σ k c hc'
      have hnot : ¬IsResolution σ s := by
        intro hs
        have := hs i b hσ
        simp [s] at this
      let j : Fin (2 ^ n) := bin s
      have hdata : dataPart (muxPrimeImp0 σ) j = none := by
        simp [muxPrimeImp0, j, bitsOfFin_bin, hnot]
      have hdata' : dataPart β' j = none := by
        cases hd : dataPart β' j with
        | none => rfl
        | some c =>
          have := hle (dataIdx n j) c (by simpa [dataPart, dataIdx] using hd)
          change dataPart (muxPrimeImp0 σ) j = some c at this
          rw [hdata] at this
          cases this
      let x : BitString (2 ^ n) := Function.update (defaultResolution (dataPart β')) j true
      have hres_x : IsResolution (dataPart β') x := by
        intro j' c hc
        by_cases hj' : j' = j
        · subst hj'; rw [hdata'] at hc; cases hc
        · simp [x, hj', isResolution_defaultResolution (dataPart β') j' c hc]
      have hres_v : IsResolution β' (joinMux n s x) := by
        rw [← joinMux_selPart_dataPart n β', isResolution_joinMux_iff]
        exact ⟨hres_β', hres_x⟩
      have hmux := (hazardFreeExt_eq_some_iff (mux n) β' false).mp hβ' (joinMux n s x) hres_v
      rw [mux_joinMux] at hmux
      simp [x, j] at hmux
  rw [hsel] at h1
  exact instabLe_antisymm hle h1

/-- **Proposition 14 (Prime implicants of `MUX_n`)**: A ternary string `γ` is a prime implicant
of `mux n` iff `γ = muxPrimeImp σ` for some (necessarily unique) `σ : TernaryString n`. -/
public theorem prop14_isPrimeImplicant_mux_iff {n : ℕ} (γ : TernaryString (n + 2 ^ n)) :
    IsPrimeImplicant (mux n) γ ↔ ∃ σ : TernaryString n, γ = muxPrimeImp σ := by
  constructor
  · intro hγ
    refine ⟨selPart γ, ?_⟩
    exact (hγ.2 (muxPrimeImp (selPart γ)) (isImplicant_muxPrimeImp (selPart γ))
      (muxPrimeImp_instabLe_of_isImplicant hγ.1)).symm
  · rintro ⟨σ, rfl⟩
    exact isPrimeImplicant_muxPrimeImp σ

/-- **Proposition 14 (Prime implicates of `MUX_n`)**: A ternary string `γ` is a prime implicate
of `mux n` iff `γ = muxPrimeImp0 σ` for some (necessarily unique) `σ : TernaryString n`. -/
public theorem prop14_isPrimeImplicate_mux_iff {n : ℕ} (γ : TernaryString (n + 2 ^ n)) :
    IsPrimeImplicate (mux n) γ ↔ ∃ σ : TernaryString n, γ = muxPrimeImp0 σ := by
  constructor
  · intro hγ
    refine ⟨selPart γ, ?_⟩
    exact (hγ.2 (muxPrimeImp0 (selPart γ)) (isImplicate_muxPrimeImp0 (selPart γ))
      (muxPrimeImp0_instabLe_of_isImplicate hγ.1)).symm
  · rintro ⟨σ, rfl⟩
    exact isPrimeImplicate_muxPrimeImp0 σ

public theorem muxPrimeImp_injective {n : ℕ} : Function.Injective (@muxPrimeImp n) := by
  intro σ₁ σ₂ h
  have := congrArg selPart h
  simpa [muxPrimeImp] using this

public theorem muxPrimeImp0_injective {n : ℕ} : Function.Injective (@muxPrimeImp0 n) := by
  intro σ₁ σ₂ h
  have := congrArg selPart h
  simpa [muxPrimeImp0] using this

/-! ### Proposition 15: Inductive Structure of the `MUX_n` KW Communication Matrix -/

/-- The valid-answer relation `DiffersStableAt (muxPrimeImp α) (muxPrimeImp0 β) idx`. -/
@[expose] public def muxKWRel (n : ℕ) (α β : TernaryString n) (idx : Fin (n + 2 ^ n)) : Prop :=
  DiffersStableAt (muxPrimeImp α) (muxPrimeImp0 β) idx

public theorem muxKWRel_selIdx {n : ℕ} (α β : TernaryString n) (i : Fin n) :
    muxKWRel n α β (selIdx n i) ↔ DiffersStableAt α β i := by
  simp [muxKWRel, differsStableAt_iff, muxPrimeImp_selIdx, muxPrimeImp0_selIdx]

public theorem muxKWRel_dataIdx {n : ℕ} (α β : TernaryString n) (j : Fin (2 ^ n)) :
    muxKWRel n α β (dataIdx n j) ↔
      IsResolution α (bitsOfFin n j) ∧ IsResolution β (bitsOfFin n j) := by
  classical
  have ha_eq : muxPrimeImp α (dataIdx n j) =
      if IsResolution α (bitsOfFin n j) then some true else none := by
    change dataPart (muxPrimeImp α) j = _
    rw [muxPrimeImp, dataPart_joinMux]
  have hb_eq : muxPrimeImp0 β (dataIdx n j) =
      if IsResolution β (bitsOfFin n j) then some false else none := by
    change dataPart (muxPrimeImp0 β) j = _
    rw [muxPrimeImp0, dataPart_joinMux]
  simp only [muxKWRel, differsStableAt_iff, ha_eq, hb_eq]
  by_cases hα : IsResolution α (bitsOfFin n j) <;>
    by_cases hβ : IsResolution β (bitsOfFin n j) <;>
    simp [hα, hβ]

/-- Embed a `mux n` coordinate into the left (`s_1 = 0`) half of `mux (n + 1)`. -/
@[expose] public def leftMuxIdx (n : ℕ) (k : Fin (n + 2 ^ n)) : Fin ((n + 1) + 2 ^ (n + 1)) :=
  if hk : k.1 < n then selIdx (n + 1) ⟨k.1 + 1, by omega⟩
  else dataIdx (n + 1) ⟨k.1 - n, by
    have := k.isLt; rw [pow_succ']; omega⟩

/-- Embed a `mux n` coordinate into the right (`s_1 = 1`) half of `mux (n + 1)`. -/
@[expose] public def rightMuxIdx (n : ℕ) (k : Fin (n + 2 ^ n)) : Fin ((n + 1) + 2 ^ (n + 1)) :=
  if hk : k.1 < n then selIdx (n + 1) ⟨k.1 + 1, by omega⟩
  else dataIdx (n + 1) ⟨2 ^ n + (k.1 - n), by
    have := k.isLt; rw [pow_succ']; omega⟩

public theorem leftMuxIdx_selIdx {n : ℕ} (i : Fin n) :
    leftMuxIdx n (selIdx n i) = selIdx (n + 1) i.succ := by
  simp [leftMuxIdx, selIdx]

public theorem rightMuxIdx_selIdx {n : ℕ} (i : Fin n) :
    rightMuxIdx n (selIdx n i) = selIdx (n + 1) i.succ := by
  simp [rightMuxIdx, selIdx]

public theorem leftMuxIdx_dataIdx {n : ℕ} (j : Fin (2 ^ n)) :
    leftMuxIdx n (dataIdx n j) = dataIdx (n + 1) ⟨j.1, by
      have := j.isLt; rw [pow_succ']; omega⟩ := by
  have hn : ¬(n + j.1 < n) := by omega
  simp [leftMuxIdx, dataIdx, hn]

public theorem rightMuxIdx_dataIdx {n : ℕ} (j : Fin (2 ^ n)) :
    rightMuxIdx n (dataIdx n j) = dataIdx (n + 1) ⟨2 ^ n + j.1, by
      have := j.isLt; rw [pow_succ']; omega⟩ := by
  have hn : ¬(n + j.1 < n) := by omega
  simp [rightMuxIdx, dataIdx, hn]

/-- **Proposition 15 (Inductive structure, `s_1 = 0` block `M_0`)**: If `a ∈ {0, u}` and
`b ∈ {0, u}`, any valid answer of `muxKWRel n α β` maps via `leftMuxIdx n` to a valid answer
of `muxKWRel (n + 1) (Fin.cons a α) (Fin.cons b β)`. -/
public theorem prop15_left_block {n : ℕ} {a b : Option Bool}
    (ha : BitInstabLe a (some false)) (hb : BitInstabLe b (some false))
    (α β : TernaryString n) (k : Fin (n + 2 ^ n))
    (hk : muxKWRel n α β k) :
    muxKWRel (n + 1) (Fin.cons a α) (Fin.cons b β) (leftMuxIdx n k) := by
  by_cases hkn : k.1 < n
  · let i : Fin n := ⟨k.1, hkn⟩
    have hki : k = selIdx n i := by ext; simp [i, selIdx]
    rw [hki, leftMuxIdx_selIdx, muxKWRel_selIdx]
    rw [hki, muxKWRel_selIdx] at hk
    simpa only [differsStableAt_iff, Fin.cons_succ] using hk
  · let j : Fin (2 ^ n) := ⟨k.1 - n, by have := k.isLt; omega⟩
    have hkj : k = dataIdx n j := by ext; simp [dataIdx, j]; omega
    rw [hkj, leftMuxIdx_dataIdx, muxKWRel_dataIdx]
    rw [hkj, muxKWRel_dataIdx] at hk
    have hjlt : j.1 < 2 ^ n := j.isLt
    have hbits := bitsOfFin_succ_lt (⟨j.1, by rw [pow_succ']; omega⟩ : Fin (2 ^ (n + 1))) hjlt
    rw [hbits]
    refine ⟨?_, ?_⟩
    · intro i c hc
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero] at hc ⊢
        exact Option.some.inj (ha c hc)
      | succ i' => exact hk.1 i' c (by simpa using hc)
    · intro i c hc
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero] at hc ⊢
        exact Option.some.inj (hb c hc)
      | succ i' => exact hk.2 i' c (by simpa using hc)

/-- **Proposition 15 (Inductive structure, `s_1 = 1` block `M_1`)**: If `a ∈ {1, u}` and
`b ∈ {1, u}`, any valid answer of `muxKWRel n α β` maps via `rightMuxIdx n` to a valid answer
of `muxKWRel (n + 1) (Fin.cons a α) (Fin.cons b β)`. -/
public theorem prop15_right_block {n : ℕ} {a b : Option Bool}
    (ha : BitInstabLe a (some true)) (hb : BitInstabLe b (some true))
    (α β : TernaryString n) (k : Fin (n + 2 ^ n))
    (hk : muxKWRel n α β k) :
    muxKWRel (n + 1) (Fin.cons a α) (Fin.cons b β) (rightMuxIdx n k) := by
  by_cases hkn : k.1 < n
  · let i : Fin n := ⟨k.1, hkn⟩
    have hki : k = selIdx n i := by ext; simp [i, selIdx]
    rw [hki, rightMuxIdx_selIdx, muxKWRel_selIdx]
    rw [hki, muxKWRel_selIdx] at hk
    simpa only [differsStableAt_iff, Fin.cons_succ] using hk
  · let j : Fin (2 ^ n) := ⟨k.1 - n, by have := k.isLt; omega⟩
    have hkj : k = dataIdx n j := by ext; simp [dataIdx, j]; omega
    rw [hkj, rightMuxIdx_dataIdx, muxKWRel_dataIdx]
    rw [hkj, muxKWRel_dataIdx] at hk
    have hjlt : 2 ^ n + j.1 < 2 ^ (n + 1) := by rw [pow_succ']; omega
    rw [bitsOfFin_succ_add j hjlt]
    refine ⟨?_, ?_⟩
    · intro i c hc
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero] at hc ⊢
        exact Option.some.inj (ha c hc)
      | succ i' => exact hk.1 i' c (by simpa using hc)
    · intro i c hc
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero] at hc ⊢
        exact Option.some.inj (hb c hc)
      | succ i' => exact hk.2 i' c (by simpa using hc)

/-- **Proposition 15 (Inductive structure, `s_1` selector blocks)**: When `a` and `b` are
opposite stable bits (`0` and `1`, or `1` and `0`), `selIdx (n + 1) 0` is a valid answer. -/
public theorem prop15_selector_block {n : ℕ} {a b : Option Bool}
    (ha : a ≠ none) (hb : b ≠ none) (hab : a ≠ b)
    (α β : TernaryString n) :
    muxKWRel (n + 1) (Fin.cons a α) (Fin.cons b β) (selIdx (n + 1) 0) := by
  rw [muxKWRel_selIdx]
  exact ⟨hab, ha, hb⟩

/-- **Proposition 15 (Base case `n = 1`)**: Characterization of valid answers for `KW_{MUX_1}^u`
on prime implicants and prime implicates. -/
public theorem prop15_mux_kw_one (a b : Option Bool) :
    (muxKWRel 1 (fun _ => a) (fun _ => b) (selIdx 1 0) ↔
      (a = some true ∧ b = some false) ∨ (a = some false ∧ b = some true)) ∧
    (muxKWRel 1 (fun _ => a) (fun _ => b) (dataIdx 1 ⟨0, by decide⟩) ↔
      BitInstabLe a (some false) ∧ BitInstabLe b (some false)) ∧
    (muxKWRel 1 (fun _ => a) (fun _ => b) (dataIdx 1 ⟨1, by decide⟩) ↔
      BitInstabLe a (some true) ∧ BitInstabLe b (some true)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [muxKWRel_selIdx, differsStableAt_iff]
  · rw [muxKWRel_dataIdx]
    have hbits : bitsOfFin 1 ⟨0, by decide⟩ = fun _ => false := by
      have h := bitsOfFin_succ_cast (n := 0) ⟨0, by decide⟩ (by decide)
      ext i
      rw [Subsingleton.elim i 0]
      exact congrFun h 0
    rw [hbits]
    simp only [isResolution_iff, Fin.forall_fin_one]
    constructor
    · rintro ⟨ha, hb⟩
      exact ⟨fun c hc => congrArg some (ha c hc), fun c hc => congrArg some (hb c hc)⟩
    · rintro ⟨ha, hb⟩
      exact ⟨fun c hc => Option.some.inj (ha c hc), fun c hc => Option.some.inj (hb c hc)⟩
  · rw [muxKWRel_dataIdx]
    have hbits : bitsOfFin 1 ⟨1, by decide⟩ = fun _ => true := by
      have h := bitsOfFin_succ_add (n := 0) ⟨0, by decide⟩ (by decide)
      ext i
      rw [Subsingleton.elim i 0]
      exact congrFun h 0
    rw [hbits]
    simp only [isResolution_iff, Fin.forall_fin_one]
    constructor
    · rintro ⟨ha, hb⟩
      exact ⟨fun c hc => congrArg some (ha c hc), fun c hc => congrArg some (hb c hc)⟩
    · rintro ⟨ha, hb⟩
      exact ⟨fun c hc => Option.some.inj (ha c hc), fun c hc => Option.some.inj (hb c hc)⟩

/-- **Proposition 15 (Exact coordinate characterization for `n + 1`)**: Describes `muxKWRel (n+1)`
on every selector and data coordinate in terms of `s_1` and `muxKWRel n`. -/
public theorem prop15_mux_kw_succ {n : ℕ} (α β : TernaryString n) (a b : Option Bool) :
    (muxKWRel (n + 1) (Fin.cons a α) (Fin.cons b β) (selIdx (n + 1) 0) ↔
      (a = some true ∧ b = some false) ∨ (a = some false ∧ b = some true)) ∧
    (∀ i : Fin n, muxKWRel (n + 1) (Fin.cons a α) (Fin.cons b β) (selIdx (n + 1) i.succ) ↔
      muxKWRel n α β (selIdx n i)) ∧
    (∀ j : Fin (2 ^ n),
      muxKWRel (n + 1) (Fin.cons a α) (Fin.cons b β)
        (dataIdx (n + 1) ⟨j.1, by rw [pow_succ']; omega⟩) ↔
      BitInstabLe a (some false) ∧ BitInstabLe b (some false) ∧
        muxKWRel n α β (dataIdx n j)) ∧
    (∀ j : Fin (2 ^ n),
      muxKWRel (n + 1) (Fin.cons a α) (Fin.cons b β)
        (dataIdx (n + 1) ⟨2 ^ n + j.1, by rw [pow_succ']; omega⟩) ↔
      BitInstabLe a (some true) ∧ BitInstabLe b (some true) ∧
        muxKWRel n α β (dataIdx n j)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [muxKWRel_selIdx, differsStableAt_iff]; rfl
  · intro i
    rw [muxKWRel_selIdx, muxKWRel_selIdx]
    rfl
  · intro j
    rw [muxKWRel_dataIdx, muxKWRel_dataIdx]
    rw [bitsOfFin_succ_cast j (by rw [pow_succ']; omega)]
    constructor
    · rintro ⟨ha, hb⟩
      refine ⟨fun c hc => congrArg some (ha 0 c (by simpa using hc)),
        fun c hc => congrArg some (hb 0 c (by simpa using hc)),
        ⟨fun i c hc => ha i.succ c (by simpa using hc),
         fun i c hc => hb i.succ c (by simpa using hc)⟩⟩
    · rintro ⟨ha, hb, hα, hβ⟩
      refine ⟨Fin.cases (fun c hc => Option.some.inj (ha c hc)) (fun i c hc => hα i c hc),
        Fin.cases (fun c hc => Option.some.inj (hb c hc)) (fun i c hc => hβ i c hc)⟩
  · intro j
    rw [muxKWRel_dataIdx, muxKWRel_dataIdx]
    rw [bitsOfFin_succ_add j (by rw [pow_succ']; omega)]
    constructor
    · rintro ⟨ha, hb⟩
      refine ⟨fun c hc => congrArg some (ha 0 c (by simpa using hc)),
        fun c hc => congrArg some (hb 0 c (by simpa using hc)),
        ⟨fun i c hc => ha i.succ c (by simpa using hc),
         fun i c hc => hb i.succ c (by simpa using hc)⟩⟩
    · rintro ⟨ha, hb, hα, hβ⟩
      refine ⟨Fin.cases (fun c hc => Option.some.inj (ha c hc)) (fun i c hc => hα i c hc),
        Fin.cases (fun c hc => Option.some.inj (hb c hc)) (fun i c hc => hβ i c hc)⟩

end Papers.lipics_itcs_2023_74

end
