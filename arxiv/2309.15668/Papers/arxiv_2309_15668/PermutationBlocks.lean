module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shenghua Li, Maximilien Gadouleau, Jiaojiao
   Wang, Dabin Zheng, "A New Centralized Multi-Node Repair Scheme of MSR codes with
   Error-Correcting Capability", arXiv:2309.15668 (v1), https://arxiv.org/abs/2309.15668.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_15668.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Weighted Cyclic-Shift Permutation Blocks, Construction 2, and Zero-Sum Hyperplanes

This module formalizes the permutation-matrix building blocks, Construction 2, and the zero-sum
hyperplane partition of Section IV (*MSR Codes with the UER $(h, d)$-Optimal Access Property*,
`MSR_CEM2.tex:467-555`) and Appendix A (`MSR_CEM2.tex:701-733`) of Shenghua Li, Maximilien
Gadouleau, Jiaojiao Wang, and Dabin Zheng, *"A New Centralized Multi-Node Repair Scheme of MSR
codes with Error-Correcting Capability"* (`arXiv:2309.15668v1`), proved under standard Lean
axioms:

* **Weighted cyclic-shift permutation matrices (`shiftMulMatrix`) and `shiftBeta`**: the
  $s^m \times s^m$ weighted coordinate-shift matrix $A_p = \sum_a \lambda_{p, a_p} e_a
  e_{a(p; a_p \oplus 1)}^T$ (Eq. (15) `\label{perm}`), its power action `(A_p ^ t) *ᵥ v` via the
  cyclic product $\beta_{p, u, t}$ (`shiftBeta`, Eq. (17) `\label{beta}`), the identity
  $A_p^s = w I_m$, and **Proposition 1** (`prop_Pbj2`, `\label{Pbj2}`, Appendix A): invertibility
  of $A_p$ (`isUnit_shiftMulMatrix`), commutativity $A_{p_1} A_{p_2} = A_{p_2} A_{p_1}$ for
  $p_1 \neq p_2$ (`shiftMulMatrix_comm`), and invertibility of differences $A_{p_1} - A_{p_2}$ for
  $p_1 \neq p_2$ and $w_1 \neq w_2$ (`isUnit_shiftMulMatrix_sub`).
* **Construction 2 (`construction2Matrix`, `construction2Code`, `\label{c2}`)**: the $(n, k, s^n)$
  array code over a finite field $\mathbb{F}$ with primitive element $\gamma$ defined by the
  block parity-check equations $\sum_{i=1}^n \beta_{i, a_i, t} c_{i, a(i; a_i \oplus t)} = 0$
  (Eq. (16) `\label{pc2}`, `mem_construction2Code_iff`), together with nonzero, non-unity, and
  injectivity properties of the powers $\gamma^{i+1}$ (`gamma_pow_ne_zero`, `gamma_pow_ne_one`,
  `gamma_pow_inj`).
* **Zero-sum hyperplane $\Gamma(h, s)$ (`zeroSumHyperplane`, Eq. (19) `\label{Ahs}`) and
  Lemma 3 (`lemma_lmAs`, `\label{lmAs}`, Eq. (20) `\label{Zhs}`)**: cardinality
  $|\Gamma(h, s)| = s^{h-1}$ (`card_zeroSumHyperplane`) and unique representation of every
  $v \in \mathbb{Z}_s^h$ as $b(i; b_i \oplus t)$ for $b \in \Gamma(h, s)$ and $t \in \mathbb{Z}_s$.
-/

public section

namespace Papers.arxiv_2309_15668

open scoped Matrix
open TauCeti

/-! ### Weighted cyclic-shift weights and matrices -/

/-- The cyclic-shift weight $\lambda_u \in F$ for $u \in \mathbb{Z}_s$, equal to `w` at $u = 0$
and `1` for all $u \neq 0$ (Construction 2, `\label{c2}`). -/
@[expose] def shiftWeight {F : Type*} [One F] {s : ℕ} (w : F) (u : ZMod s) : F :=
  if u = 0 then w else 1

/-- Unapplied defining equation for `shiftWeight`. -/
theorem shiftWeight_def {F : Type*} [One F] {s : ℕ} (w : F) :
    shiftWeight w = fun u : ZMod s ↦ if u = 0 then w else 1 := rfl

/-- Evaluation of `shiftWeight`. -/
@[simp]
theorem shiftWeight_apply {F : Type*} [One F] {s : ℕ} (w : F) (u : ZMod s) :
    shiftWeight w u = if u = 0 then w else 1 := rfl

/-- At `u = 0`, `shiftWeight w 0 = w`. -/
theorem shiftWeight_zero {F : Type*} [One F] {s : ℕ} (w : F) :
    shiftWeight w (0 : ZMod s) = w := by
  simp [shiftWeight]

/-- For `u ≠ 0`, `shiftWeight w u = 1`. -/
theorem shiftWeight_of_ne_zero {F : Type*} [One F] {s : ℕ} (w : F) {u : ZMod s} (hu : u ≠ 0) :
    shiftWeight w u = 1 := by
  simp [shiftWeight, hu]

/-- When `w ≠ 0` in a nontrivial semiring, `shiftWeight w u ≠ 0` for all `u : ZMod s`. -/
theorem shiftWeight_ne_zero {F : Type*} [Semiring F] [Nontrivial F] {s : ℕ} {w : F} (hw : w ≠ 0)
    (u : ZMod s) : shiftWeight w u ≠ 0 := by
  by_cases hu : u = 0
  · subst hu; simpa using hw
  · simp [hu]

/-- The $s^m \times s^m$ weighted cyclic-shift permutation matrix
$A_p = \sum_{a \in \mathbb{Z}_s^m} \lambda_{p, a_p} e_a e_{a(p; a_p \oplus 1)}^T$
(Eq. (15) `\label{perm}` and Eq. (26) `\label{bj}`). -/
@[expose] def shiftMulMatrix {F : Type*} [Zero F] [One F] {m s : ℕ} (p : Fin m) (w : F) :
    Matrix (SubpacketCoord m s) (SubpacketCoord m s) F :=
  fun a b ↦ if b = replaceDigit a p (a p + 1) then shiftWeight w (a p) else 0

/-- Unapplied defining equation for `shiftMulMatrix`. -/
theorem shiftMulMatrix_def {F : Type*} [Zero F] [One F] {m s : ℕ} (p : Fin m) (w : F) :
    shiftMulMatrix p w =
      fun a b : SubpacketCoord m s ↦
        if b = replaceDigit a p (a p + 1) then shiftWeight w (a p) else 0 := rfl

/-- Entry evaluation of `shiftMulMatrix`. -/
@[simp]
theorem shiftMulMatrix_apply {F : Type*} [Zero F] [One F] {m s : ℕ} (p : Fin m) (w : F)
    (a b : SubpacketCoord m s) :
    shiftMulMatrix p w a b =
      if b = replaceDigit a p (a p + 1) then shiftWeight w (a p) else 0 := rfl

/-- Matrix-vector multiplication by `shiftMulMatrix p w`:
`(shiftMulMatrix p w *ᵥ v) a = shiftWeight w (a p) * v (replaceDigit a p (a p + 1))`. -/
theorem shiftMulMatrix_mulVec {F : Type*} [Semiring F] {m s : ℕ} [NeZero s] (p : Fin m) (w : F)
    (v : SubpacketCoord m s → F) (a : SubpacketCoord m s) :
    (shiftMulMatrix p w *ᵥ v) a = shiftWeight w (a p) * v (replaceDigit a p (a p + 1)) := by
  simp only [Matrix.mulVec, dotProduct, shiftMulMatrix_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-! ### Cyclic weight products (`shiftBeta`) and matrix powers -/

/-- The cyclic weight product $\beta_{u, t} = \prod_{v = u}^{u \oplus (t - 1)} \lambda_v$
defined recursively by $\beta_{u, 0} = 1$ and $\beta_{u, t+1} = \lambda_u \beta_{u \oplus 1, t}$
(Section IV, Eq. (17) `\label{beta}`). -/
@[expose] def shiftBeta {F : Type*} [Monoid F] {s : ℕ} (w : F) (u : ZMod s) : ℕ → F
  | 0 => 1
  | t + 1 => shiftWeight w u * shiftBeta w (u + 1) t

/-- Base case `t = 0` of `shiftBeta`. -/
@[simp]
theorem shiftBeta_zero {F : Type*} [Monoid F] {s : ℕ} (w : F) (u : ZMod s) :
    shiftBeta w u 0 = 1 := rfl

/-- Inductive step `t + 1` of `shiftBeta`. -/
@[simp]
theorem shiftBeta_succ {F : Type*} [Monoid F] {s : ℕ} (w : F) (u : ZMod s) (t : ℕ) :
    shiftBeta w u (t + 1) = shiftWeight w u * shiftBeta w (u + 1) t := rfl

/-- At `t = 1`, `shiftBeta w u 1 = shiftWeight w u`. -/
theorem shiftBeta_one {F : Type*} [Monoid F] {s : ℕ} (w : F) (u : ZMod s) :
    shiftBeta w u 1 = shiftWeight w u := by
  simp

/-- Multiplicative splitting of `shiftBeta` at `t₁ + t₂`. -/
theorem shiftBeta_add {F : Type*} [Monoid F] {s : ℕ} (w : F) (u : ZMod s) (t₁ t₂ : ℕ) :
    shiftBeta w u (t₁ + t₂) = shiftBeta w u t₁ * shiftBeta w (u + (t₁ : ZMod s)) t₂ := by
  induction t₁ generalizing u with
  | zero =>
    simp
  | succ t₁ ih =>
    have hcast : u + 1 + (t₁ : ZMod s) = u + ((t₁ + 1 : ℕ) : ZMod s) := by
      push_cast
      ring
    calc
      shiftBeta w u (t₁ + 1 + t₂)
          = shiftWeight w u * shiftBeta w (u + 1) (t₁ + t₂) := by
            rw [Nat.add_right_comm, shiftBeta_succ]
      _ = shiftWeight w u * (shiftBeta w (u + 1) t₁ * shiftBeta w (u + 1 + (t₁ : ZMod s)) t₂) := by
            rw [ih]
      _ = (shiftWeight w u * shiftBeta w (u + 1) t₁) *
            shiftBeta w (u + ((t₁ + 1 : ℕ) : ZMod s)) t₂ := by
            rw [mul_assoc, hcast]
      _ = shiftBeta w u (t₁ + 1) * shiftBeta w (u + ((t₁ + 1 : ℕ) : ZMod s)) t₂ := rfl

/-- Action of the `t`-th power `(shiftMulMatrix p w) ^ t` on a vector `v`. -/
theorem shiftMulMatrix_pow_mulVec {F : Type*} [Semiring F] {m s : ℕ} [NeZero s] (p : Fin m)
    (w : F) (t : ℕ) (v : SubpacketCoord m s → F) (a : SubpacketCoord m s) :
    ((shiftMulMatrix p w ^ t) *ᵥ v) a =
      shiftBeta w (a p) t * v (replaceDigit a p (a p + (t : ZMod s))) := by
  induction t generalizing a with
  | zero =>
    simp
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, shiftMulMatrix_mulVec, ih]
    simp only [replaceDigit_same, replaceDigit_replaceDigit_same, shiftBeta_succ, mul_assoc]
    have hcast : a p + 1 + (t : ZMod s) = a p + ((t + 1 : ℕ) : ZMod s) := by
      push_cast
      ring
    rw [hcast]

private theorem shiftBeta_of_le_s {F : Type*} [Monoid F] {s : ℕ} [NeZero s] (w : F) :
    ∀ (r : ℕ), r ≤ s → ∀ (u : ZMod s),
      shiftBeta w u r = if (-u).val < r then w else 1
  | 0, _, u => by simp
  | r + 1, hrs, u => by
    have hs_pos : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
    by_cases hu : u = 0
    · subst hu
      by_cases hs1 : s = 1
      · subst hs1
        have hr0 : r = 0 := by omega
        subst hr0
        simp
      · have hs2 : 2 ≤ s := by omega
        have h1val : (-(1 : ZMod s)).val = s - 1 := by
          have heq : (-(1 : ZMod s)) = (((s - 1 : ℕ) : ZMod s)) := by
            rw [Nat.cast_sub (by omega : 1 ≤ s), ZMod.natCast_self, Nat.cast_one, zero_sub]
          rw [heq, ZMod.val_natCast_of_lt (by omega)]
        rw [shiftBeta_succ, shiftWeight_zero, zero_add, shiftBeta_of_le_s w r (by omega) 1]
        simp [h1val, show ¬ s - 1 < r by omega]
    · have hu_val_pos : 0 < (-u).val := by
        rw [Nat.pos_iff_ne_zero]
        intro h0
        have hneg0 : -u = 0 := (ZMod.val_eq_zero (-u)).mp h0
        exact hu (neg_eq_zero.mp hneg0)
      have hu1_val : (-(u + 1)).val = (-u).val - 1 := by
        have hlt : (-u).val < s := ZMod.val_lt (-u)
        have heq : -(u + 1) = ((((-u).val - 1 : ℕ) : ZMod s)) := by
          rw [Nat.cast_sub hu_val_pos, ZMod.natCast_zmod_val, Nat.cast_one]
          ring
        rw [heq, ZMod.val_natCast_of_lt (by omega)]
      rw [shiftBeta_succ, shiftWeight_of_ne_zero w hu, one_mul,
        shiftBeta_of_le_s w r (by omega) (u + 1), hu1_val]
      by_cases hlt : (-u).val < r + 1
      · simp [hlt, show (-u).val - 1 < r by omega]
      · simp [hlt, show ¬ (-u).val - 1 < r by omega]

/-- Over a full cycle of length `s`, the product $\beta_{u, s}$ equals `w`
(Section IV, line 492: $\prod_{u=0}^{s-1} \lambda_{i, u} = \gamma^i$). -/
theorem shiftBeta_s {F : Type*} [Monoid F] {s : ℕ} [NeZero s] (w : F) (u : ZMod s) :
    shiftBeta w u s = w := by
  rw [shiftBeta_of_le_s w s le_rfl u]
  simp [ZMod.val_lt (-u)]

/-- For any `[NeZero s]`, the `s`-th power of `shiftMulMatrix p w` equals `w • 1`
(Section IV, line 492: $A_i^s = \gamma^i I$). -/
theorem shiftMulMatrix_pow_s {F : Type*} [Semiring F] {m s : ℕ} [NeZero s] (p : Fin m) (w : F) :
    (shiftMulMatrix (s := s) p w) ^ s =
      w • (1 : Matrix (SubpacketCoord m s) (SubpacketCoord m s) F) := by
  ext a b
  have hvec := shiftMulMatrix_pow_mulVec p w s (Pi.single b 1) a
  have hlhs : ((shiftMulMatrix p w ^ s) *ᵥ Pi.single b 1) a = (shiftMulMatrix p w ^ s) a b := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hlhs, shiftBeta_s, ZMod.natCast_self, add_zero, replaceDigit_self] at hvec
  rw [hvec]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab]

/-- Equation (17) (`\label{beta}`): periodicity of `shiftBeta` modulo `s`,
$\beta_{u, j \cdot s + t'} = w^j \beta_{u, t'}$. -/
theorem shiftBeta_divMod {F : Type*} [Monoid F] {s : ℕ} [NeZero s] (w : F) (u : ZMod s)
    (j t' : ℕ) :
    shiftBeta w u (j * s + t') = w ^ j * shiftBeta w u t' := by
  have hmul : shiftBeta w u (j * s) = w ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul, shiftBeta_add, ih]
      have hcast : u + ((j * s : ℕ) : ZMod s) = u := by
        simp
      rw [hcast, shiftBeta_s, pow_succ]
  rw [shiftBeta_add, hmul]
  have hcast : u + ((j * s : ℕ) : ZMod s) = u := by
    simp
  rw [hcast]

/-! ### Proposition 1 (`\label{Pbj2}`, Appendix A): Invertibility and Commutativity -/

/-- Proposition 1 (i) (`\label{Pbj2}`, Appendix A): for any `w ≠ 0` over a field `F` and
`[NeZero s]`, `shiftMulMatrix p w` is invertible (`IsUnit`). -/
theorem isUnit_shiftMulMatrix {F : Type*} [Field F] {m s : ℕ} [NeZero s] (p : Fin m) {w : F}
    (hw : w ≠ 0) : IsUnit (shiftMulMatrix (s := s) p w) := by
  have hpow : IsUnit ((shiftMulMatrix (s := s) p w) ^ s) := by
    rw [shiftMulMatrix_pow_s]
    refine ⟨⟨w • 1, w⁻¹ • 1, ?_, ?_⟩, rfl⟩
    · ext a b
      by_cases hab : a = b
      · subst hab; simp [Matrix.mul_apply, Matrix.one_apply, mul_inv_cancel₀ hw]
      · simp [Matrix.mul_apply, Matrix.one_apply, hab]
    · ext a b
      by_cases hab : a = b
      · subst hab; simp [Matrix.mul_apply, Matrix.one_apply, inv_mul_cancel₀ hw]
      · simp [Matrix.mul_apply, Matrix.one_apply, hab]
  exact (isUnit_pow_iff (NeZero.ne s)).mp hpow

/-- Proposition 1 (ii) (`\label{Pbj2}`, Appendix A): weighted cyclic-shift matrices along distinct
coordinates `p₁ ≠ p₂` commute over any commutative semiring. -/
theorem shiftMulMatrix_comm {F : Type*} [CommSemiring F] {m s : ℕ} [NeZero s] {p₁ p₂ : Fin m}
    (hp : p₁ ≠ p₂) (w₁ w₂ : F) :
    shiftMulMatrix (s := s) p₁ w₁ * shiftMulMatrix (s := s) p₂ w₂ =
      shiftMulMatrix (s := s) p₂ w₂ * shiftMulMatrix (s := s) p₁ w₁ := by
  let A₁ : Matrix (SubpacketCoord m s) (SubpacketCoord m s) F := shiftMulMatrix p₁ w₁
  let A₂ : Matrix (SubpacketCoord m s) (SubpacketCoord m s) F := shiftMulMatrix p₂ w₂
  change A₁ * A₂ = A₂ * A₁
  ext a b
  have h1 : ((A₁ * A₂) *ᵥ Pi.single b 1) a = (A₁ * A₂) a b := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have h2 : ((A₂ * A₁) *ᵥ Pi.single b 1) a = (A₂ * A₁) a b := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [← h1, ← h2, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  dsimp only [A₁, A₂]
  simp only [shiftMulMatrix_mulVec, replaceDigit_of_ne _ _ hp.symm, replaceDigit_of_ne _ _ hp]
  rw [replaceDigit_comm a hp, mul_left_comm]

private theorem shiftMulMatrix_sub_mulVec_eq_zero {F : Type*} [Field F] {m s : ℕ} [NeZero s]
    {p₁ p₂ : Fin m} (hp : p₁ ≠ p₂) {w₁ w₂ : F} (hw₁ : w₁ ≠ 0) (hw : w₁ ≠ w₂)
    {x : SubpacketCoord m s → F}
    (hx : (shiftMulMatrix p₁ w₁ - shiftMulMatrix p₂ w₂) *ᵥ x = 0) :
    x = 0 := by
  have hstep : ∀ a : SubpacketCoord m s,
      x a = (shiftWeight w₁ (a p₁ - 1))⁻¹ * shiftWeight w₂ (a p₂) *
        x (replaceDigit (replaceDigit a p₁ (a p₁ - 1)) p₂ (a p₂ + 1)) := by
    intro a
    let c := replaceDigit a p₁ (a p₁ - 1)
    have hc := congrFun hx c
    simp only [Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hc
    rw [shiftMulMatrix_mulVec, shiftMulMatrix_mulVec] at hc
    have hcp2 : c p₂ = a p₂ := replaceDigit_of_ne a (a p₁ - 1) hp.symm
    simp only [c, replaceDigit_same, sub_add_cancel, replaceDigit_replaceDigit_same,
      replaceDigit_self, hcp2] at hc
    have hne : shiftWeight w₁ (a p₁ - 1) ≠ 0 := shiftWeight_ne_zero hw₁ _
    calc
      x a = (shiftWeight w₁ (a p₁ - 1))⁻¹ * (shiftWeight w₁ (a p₁ - 1) * x a) := by
            rw [inv_mul_cancel_left₀ hne]
      _ = (shiftWeight w₁ (a p₁ - 1))⁻¹ *
            (shiftWeight w₂ (a p₂) * x (replaceDigit c p₂ (a p₂ + 1))) := by
            rw [hc]
      _ = (shiftWeight w₁ (a p₁ - 1))⁻¹ * shiftWeight w₂ (a p₂) *
            x (replaceDigit (replaceDigit a p₁ (a p₁ - 1)) p₂ (a p₂ + 1)) := by
            ring
  have hiter : ∀ (t : ℕ) (a : SubpacketCoord m s),
      x a = (shiftBeta w₁ (a p₁ - (t : ZMod s)) t)⁻¹ * shiftBeta w₂ (a p₂) t *
        x (replaceDigit (replaceDigit a p₁ (a p₁ - (t : ZMod s))) p₂ (a p₂ + (t : ZMod s))) := by
    intro t
    induction t with
    | zero =>
      intro a
      simp
    | succ t ih =>
      intro a
      let a' := replaceDigit (replaceDigit a p₁ (a p₁ - 1)) p₂ (a p₂ + 1)
      have ha'1 : a' p₁ = a p₁ - 1 := by
        simp [a', hp]
      have ha'2 : a' p₂ = a p₂ + 1 := by
        simp [a']
      have hsub1 : a' p₁ - (t : ZMod s) = a p₁ - ((t + 1 : ℕ) : ZMod s) := by
        rw [ha'1]
        push_cast
        ring
      have hadd2 : a' p₂ + (t : ZMod s) = a p₂ + ((t + 1 : ℕ) : ZMod s) := by
        rw [ha'2]
        push_cast
        ring
      have hcoord : replaceDigit (replaceDigit a' p₁ (a' p₁ - (t : ZMod s))) p₂
          (a' p₂ + (t : ZMod s)) =
          replaceDigit (replaceDigit a p₁ (a p₁ - ((t + 1 : ℕ) : ZMod s))) p₂
            (a p₂ + ((t + 1 : ℕ) : ZMod s)) := by
        ext k
        by_cases hk1 : k = p₁
        · subst hk1
          simp only [replaceDigit_same, replaceDigit_of_ne _ _ hp]
          rw [hsub1]
        · by_cases hk2 : k = p₂
          · subst hk2
            simp only [replaceDigit_same]
            rw [hadd2]
          · simp [a', hk1, hk2]
      have hbeta1 : shiftBeta w₁ (a p₁ - ((t + 1 : ℕ) : ZMod s)) (t + 1) =
          shiftBeta w₁ (a' p₁ - (t : ZMod s)) t * shiftWeight w₁ (a p₁ - 1) := by
        rw [shiftBeta_add w₁ (a p₁ - ((t + 1 : ℕ) : ZMod s)) t 1, shiftBeta_one, hsub1]
        have hu : a p₁ - ((t + 1 : ℕ) : ZMod s) + (t : ZMod s) = a p₁ - 1 := by
          push_cast
          ring
        rw [hu]
      rw [hstep a, ih a', hcoord, ha'2, hbeta1, mul_inv]
      simp only [shiftBeta_succ]
      ring
  ext a
  have hs := hiter s a
  rw [ZMod.natCast_self, sub_zero, add_zero, replaceDigit_self, replaceDigit_self,
    shiftBeta_s, shiftBeta_s] at hs
  have hmul : w₁ * x a = w₂ * x a := by
    calc
      w₁ * x a = w₁ * (w₁⁻¹ * w₂ * x a) := by nth_rw 1 [hs]
      _ = (w₁ * w₁⁻¹) * (w₂ * x a) := by ring
      _ = w₂ * x a := by rw [mul_inv_cancel₀ hw₁, one_mul]
  have hdiff : (w₁ - w₂) * x a = 0 := by
    rw [sub_mul, hmul, sub_self]
  simp [(mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hw)]

/-- Proposition 1 (iii) (`\label{Pbj2}`, Appendix A): for distinct coordinates `p₁ ≠ p₂` and
distinct weights `w₁ ≠ w₂` with `w₁ ≠ 0` over a field `F`,
`shiftMulMatrix p₁ w₁ - shiftMulMatrix p₂ w₂` is invertible (`IsUnit`). -/
theorem isUnit_shiftMulMatrix_sub {F : Type*} [Field F] {m s : ℕ} [NeZero s] {p₁ p₂ : Fin m}
    (hp : p₁ ≠ p₂) {w₁ w₂ : F} (hw₁ : w₁ ≠ 0) (hw : w₁ ≠ w₂) :
    IsUnit (shiftMulMatrix (s := s) p₁ w₁ - shiftMulMatrix (s := s) p₂ w₂) := by
  let M : Matrix (SubpacketCoord m s) (SubpacketCoord m s) F :=
    shiftMulMatrix p₁ w₁ - shiftMulMatrix p₂ w₂
  have hinj : Function.Injective (Matrix.mulVecLin M) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
    exact shiftMulMatrix_sub_mulVec_eq_zero hp hw₁ hw hx
  have hbij : Function.Bijective (Matrix.mulVecLin M) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e := LinearEquiv.ofBijective (Matrix.mulVecLin M) hbij
  let M_inv : Matrix (SubpacketCoord m s) (SubpacketCoord m s) F :=
    LinearMap.toMatrix' e.symm.toLinearMap
  refine ⟨⟨M, M_inv, ?_, ?_⟩, rfl⟩
  · apply Matrix.toLin'.injective
    refine LinearMap.ext fun v ↦ ?_
    simp only [Matrix.toLin'_mul, Matrix.toLin'_one, LinearMap.id_apply, M_inv,
      Matrix.toLin'_toMatrix']
    exact e.apply_symm_apply v
  · apply Matrix.toLin'.injective
    refine LinearMap.ext fun v ↦ ?_
    simp only [Matrix.toLin'_mul, Matrix.toLin'_one, LinearMap.id_apply, M_inv,
      Matrix.toLin'_toMatrix']
    exact e.symm_apply_apply v

/-- **Proposition 1 (`\label{Pbj2}`, Appendix A)**: bundled statement of invertibility of
`shiftMulMatrix p w`, commutativity of `shiftMulMatrix p₁ w₁` and `shiftMulMatrix p₂ w₂` for
`p₁ ≠ p₂`, and invertibility of `shiftMulMatrix p₁ w₁ - shiftMulMatrix p₂ w₂` for `p₁ ≠ p₂` and
distinct weights `w₁ ≠ w₂` with `w₁ ≠ 0`. -/
theorem prop_Pbj2 {F : Type*} [Field F] {m s : ℕ} [NeZero s] :
    (∀ (p : Fin m) {w : F}, w ≠ 0 → IsUnit (shiftMulMatrix (s := s) p w)) ∧
    (∀ {p₁ p₂ : Fin m}, p₁ ≠ p₂ → ∀ (w₁ w₂ : F),
      shiftMulMatrix (s := s) p₁ w₁ * shiftMulMatrix (s := s) p₂ w₂ =
        shiftMulMatrix (s := s) p₂ w₂ * shiftMulMatrix (s := s) p₁ w₁) ∧
    (∀ {p₁ p₂ : Fin m}, p₁ ≠ p₂ → ∀ {w₁ w₂ : F}, w₁ ≠ 0 → w₁ ≠ w₂ →
      IsUnit (shiftMulMatrix (s := s) p₁ w₁ - shiftMulMatrix (s := s) p₂ w₂)) :=
  ⟨fun p _ hw ↦ isUnit_shiftMulMatrix p hw,
   fun hp w₁ w₂ ↦ shiftMulMatrix_comm hp w₁ w₂,
   fun hp _ _ hw₁ hw ↦ isUnit_shiftMulMatrix_sub hp hw₁ hw⟩

/-! ### Construction 2 (`\label{c2}`, Eq. (15) `\label{perm}`, Eq. (16) `\label{pc2}`) -/

/-- The `i`-th parity-check block matrix $A_i$ (`i : Fin n`, corresponding to $1$-indexed
$i + 1 \in [n]$) in Construction 2 (`\label{c2}`, Eq. (15) `\label{perm}`), with weight
$\lambda_{i, 0} = \gamma^{i + 1}$. -/
@[expose] def construction2Matrix {F : Type*} [Field F] {n s : ℕ} (γ : F) (i : Fin n) :
    Matrix (SubpacketCoord n s) (SubpacketCoord n s) F :=
  shiftMulMatrix i (γ ^ (i.1 + 1))

/-- Unapplied defining equation for `construction2Matrix`. -/
theorem construction2Matrix_def {F : Type*} [Field F] {n s : ℕ} (γ : F) :
    construction2Matrix (s := s) γ = fun i : Fin n ↦ shiftMulMatrix i (γ ^ (i.1 + 1)) := rfl

/-- Evaluation of `construction2Matrix`. -/
@[simp]
theorem construction2Matrix_apply {F : Type*} [Field F] {n s : ℕ} (γ : F) (i : Fin n) :
    construction2Matrix (s := s) γ i = shiftMulMatrix i (γ ^ (i.1 + 1)) := rfl

/-- **Construction 2** (`\label{c2}`): the $(n, k, s^n)$ linear array code over `F` defined by
the block parity-check matrix $[A_i^t]_{0 \le t < r,\; i \in \mathrm{Fin}\,n}$ where
$A_i = \text{construction2Matrix } \gamma\, i$ (`r = n - k`). -/
@[expose] def construction2Code {F : Type*} [Field F] {n s : ℕ} [NeZero s] (γ : F) (r : ℕ) :
    LinearArrayCode F (Fin n) (SubpacketCoord n s) :=
  arrayCheckedBy
    (fun (p : Fin r × SubpacketCoord n s) (q : Fin n × SubpacketCoord n s) ↦
      (construction2Matrix γ q.1 ^ (p.1 : ℕ)) p.2 q.2)

/-- Defining equation for `construction2Code`. -/
theorem construction2Code_def {F : Type*} [Field F] {n s : ℕ} [NeZero s] (γ : F) (r : ℕ) :
    construction2Code (s := s) γ r =
      arrayCheckedBy
        (fun (p : Fin r × SubpacketCoord n s) (q : Fin n × SubpacketCoord n s) ↦
          (construction2Matrix γ q.1 ^ (p.1 : ℕ)) p.2 q.2) := rfl

/-- Equation (16) (`\label{pc2}`): coordinatewise parity-check characterization of
`construction2Code γ r`:
$$c \in \mathcal{C} \iff \forall t \in [0, r-1],\; \forall a \in \mathbb{Z}_s^n,\quad
\sum_{i=0}^{n-1} \beta_{i, a_i, t} c_{i, a(i; a_i \oplus t)} = 0.$$ -/
theorem mem_construction2Code_iff {F : Type*} [Field F] {n s : ℕ} [NeZero s] (γ : F) (r : ℕ)
    (c : Fin n → (SubpacketCoord n s → F)) :
    c ∈ construction2Code γ r ↔
      ∀ (t : Fin r) (a : SubpacketCoord n s),
        ∑ i : Fin n,
          shiftBeta (γ ^ (i.1 + 1)) (a i) t * c i (replaceDigit a i (a i + (t : ZMod s))) = 0 := by
  rw [construction2Code_def, mem_arrayCheckedBy_iff (H :=
      fun (p : Fin r × SubpacketCoord n s) (q : Fin n × SubpacketCoord n s) ↦
        (construction2Matrix γ q.1 ^ (p.1 : ℕ)) p.2 q.2), funext_iff]
  simp only [Prod.forall, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    arrayFlattenLinearEquiv_apply, Pi.zero_apply]
  refine forall₂_congr fun t a ↦ ?_
  have hterm : ∀ i : Fin n,
      (∑ b : SubpacketCoord n s, ((construction2Matrix γ i ^ (t : ℕ)) a b) * c i b) =
        shiftBeta (γ ^ (i.1 + 1)) (a i) t * c i (replaceDigit a i (a i + (t : ZMod s))) := by
    intro i
    change ((construction2Matrix γ i ^ (t : ℕ)) *ᵥ c i) a = _
    rw [construction2Matrix_apply, shiftMulMatrix_pow_mulVec]
  simp_rw [hterm]

/-- For a primitive element $\gamma$ of a finite field $\mathbb{F}$ with $|\mathbb{F}| \ge n + 1$,
each weight $\gamma^{i+1}$ (`i : Fin n`) is nonzero. -/
theorem gamma_pow_ne_zero {F : Type*} [Field F] [Fintype F] {n : ℕ} {γ : F}
    (hγ : IsPrimitiveRoot γ (Fintype.card F - 1)) (hn : n + 1 ≤ Fintype.card F) (i : Fin n) :
    γ ^ (i.1 + 1) ≠ 0 := by
  have hi := i.isLt
  have hord : Fintype.card F - 1 ≠ 0 := by omega
  exact pow_ne_zero _ (hγ.ne_zero hord)

/-- For a primitive element $\gamma$ of a finite field $\mathbb{F}$ with $|\mathbb{F}| \ge n + 2$,
each weight $\gamma^{i+1}$ (`i : Fin n`) satisfies $\gamma^{i+1} \neq 1$
(Section IV, line 492: $\gamma^i \neq 1, \; i \in [n]$). -/
theorem gamma_pow_ne_one {F : Type*} [Field F] [Fintype F] {n : ℕ} {γ : F}
    (hγ : IsPrimitiveRoot γ (Fintype.card F - 1)) (hn : n + 2 ≤ Fintype.card F) (i : Fin n) :
    γ ^ (i.1 + 1) ≠ 1 := by
  intro heq
  have hdvd : (Fintype.card F - 1) ∣ (i.1 + 1) := (hγ.pow_eq_one_iff_dvd (i.1 + 1)).mp heq
  have hle : Fintype.card F - 1 ≤ i.1 + 1 := Nat.le_of_dvd (Nat.succ_pos _) hdvd
  omega

/-- **Boundary Counterexample to $\gamma^i \neq 1$ when $|\mathbb{F}| = n + 1$**
(`README.md#formalization-notes`,
`MSR_CEM2.tex:492`): for any primitive element $\gamma$ of a finite field $\mathbb{F}$ of size
$|\mathbb{F}| = n + 1$ with $n \ge 1$ (such as Example 2 with $n = 6$, $\mathbb{F} = \mathbb{F}_7$,
$\gamma = 3$), the last node index $i = n - 1 \in \mathrm{Fin}\, n$ satisfies
$\gamma^{i + 1} = \gamma^{|\mathbb{F}| - 1} = 1$. -/
theorem counterexample_gamma_pow_ne_one_eq_n_add_one {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {γ : F} (hγ : IsPrimitiveRoot γ (Fintype.card F - 1)) (hn : Fintype.card F = n + 1)
    (hn_pos : 1 ≤ n) :
    ∃ i : Fin n, γ ^ (i.1 + 1) = 1 := by
  refine ⟨⟨n - 1, by omega⟩, ?_⟩
  have heq : n - 1 + 1 = Fintype.card F - 1 := by omega
  rw [heq]
  exact hγ.pow_eq_one

/-- For a primitive element $\gamma$ of a finite field $\mathbb{F}$ with $|\mathbb{F}| \ge n + 1$,
the map `i : Fin n ↦ γ ^ (i.1 + 1)` is injective, so distinct nodes have distinct weights. -/
theorem gamma_pow_inj {F : Type*} [Field F] [Fintype F] {n : ℕ} {γ : F}
    (hγ : IsPrimitiveRoot γ (Fintype.card F - 1)) (hn : n + 1 ≤ Fintype.card F) :
    Function.Injective (fun i : Fin n ↦ γ ^ (i.1 + 1)) := by
  have haux : ∀ {a b : Fin n}, a.1 ≤ b.1 → γ ^ (a.1 + 1) = γ ^ (b.1 + 1) → a = b := by
    intro a b hab heq
    by_cases hlt : a.1 < b.1
    · have hγ0 : γ ≠ 0 := hγ.ne_zero (by have := b.isLt; omega)
      have heq' : γ ^ ((b.1 + 1) - (a.1 + 1)) * γ ^ (a.1 + 1) = 1 * γ ^ (a.1 + 1) := by
        calc
          γ ^ ((b.1 + 1) - (a.1 + 1)) * γ ^ (a.1 + 1)
              = γ ^ (((b.1 + 1) - (a.1 + 1)) + (a.1 + 1)) := (pow_add _ _ _).symm
          _ = γ ^ (b.1 + 1) := by rw [Nat.sub_add_cancel (by omega)]
          _ = γ ^ (a.1 + 1) := heq.symm
          _ = 1 * γ ^ (a.1 + 1) := (one_mul _).symm
      have hone : γ ^ ((b.1 + 1) - (a.1 + 1)) = 1 :=
        mul_right_cancel₀ (pow_ne_zero (a.1 + 1) hγ0) heq'
      have hdvd : (Fintype.card F - 1) ∣ ((b.1 + 1) - (a.1 + 1)) :=
        (hγ.pow_eq_one_iff_dvd _).mp hone
      have hle : Fintype.card F - 1 ≤ (b.1 + 1) - (a.1 + 1) := Nat.le_of_dvd (by omega) hdvd
      have hb := b.isLt
      omega
    · exact Fin.ext (by omega)
  intro i j hij
  rcases le_total i.1 j.1 with hle | hle
  · exact haux hle hij
  · exact (haux hle hij.symm).symm

/-! ### Zero-sum hyperplane $\Gamma(h, s)$ (Eq. (19) `\label{Ahs}`) and Lemma 3 (`\label{lmAs}`) -/

/-- Equation (19) (`\label{Ahs}`): the zero-sum hyperplane
$\Gamma(h, s) = \{ (a_1, \dots, a_h) \in \mathbb{Z}_s^h : \sum_{i=1}^h a_i = 0 \}$. -/
@[expose] def zeroSumHyperplane (h s : ℕ) : Set (Fin h → ZMod s) :=
  {b | ∑ i : Fin h, b i = 0}

/-- Defining set equation for `zeroSumHyperplane`. -/
theorem zeroSumHyperplane_def (h s : ℕ) :
    zeroSumHyperplane h s = {b : Fin h → ZMod s | ∑ i : Fin h, b i = 0} := rfl

/-- Membership characterization for `zeroSumHyperplane`. -/
@[simp]
theorem mem_zeroSumHyperplane_iff {h s : ℕ} {b : Fin h → ZMod s} :
    b ∈ zeroSumHyperplane h s ↔ ∑ i : Fin h, b i = 0 :=
  Iff.rfl

/-- Explicit equivalence `(Fin h' → ZMod s) ≃ zeroSumHyperplane (h' + 1) s` setting the zeroth
coordinate to the negative sum of the remaining `h'` coordinates. -/
@[expose] def zeroSumHyperplaneSuccEquiv (h' s : ℕ) :
    (Fin h' → ZMod s) ≃ zeroSumHyperplane (h' + 1) s where
  toFun x :=
    ⟨Fin.cons (- ∑ j : Fin h', x j) x, by
      rw [mem_zeroSumHyperplane_iff, Fin.sum_cons, neg_add_cancel]⟩
  invFun b := fun j : Fin h' ↦ b.1 j.succ
  left_inv x := by
    ext j
    simp
  right_inv b := by
    apply Subtype.ext
    ext i
    refine Fin.cases ?_ ?_ i
    · have hb := b.2
      rw [mem_zeroSumHyperplane_iff, Fin.sum_univ_succ] at hb
      dsimp only
      exact (eq_neg_of_add_eq_zero_left hb).symm
    · intro j
      simp

/-- Cardinality of the zero-sum hyperplane: $|\Gamma(h, s)| = s^{h - 1}$ for $h \ge 1, s \ge 1$
(Section IV, line 553). -/
theorem card_zeroSumHyperplane (h s : ℕ) [NeZero h] [NeZero s]
    [Fintype (zeroSumHyperplane h s)] :
    Fintype.card (zeroSumHyperplane h s) = s ^ (h - 1) := by
  obtain ⟨h', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne h)
  rw [← Fintype.card_congr (zeroSumHyperplaneSuccEquiv h' s)]
  simp [ZMod.card]

/-- **Lemma 3 (`\label{lmAs}`, Eq. (20) `\label{Zhs}`)**: for every coordinate index `i : Fin h`
and every tuple $v \in \mathbb{Z}_s^h$, there exists a unique pair $(b, t)$ with
$b \in \Gamma(h, s)$ and $t \in \mathbb{Z}_s$ such that $b(i; b_i \oplus t) = v$
(explicitly $t = \sum_j v_j$ and $b = v(i; v_i - t)$). -/
theorem lemma_lmAs {h s : ℕ} (i : Fin h) (v : Fin h → ZMod s) :
    ∃! p : zeroSumHyperplane h s × ZMod s, replaceDigit p.1.1 i (p.1.1 i + p.2) = v := by
  let t₀ : ZMod s := ∑ j : Fin h, v j
  let b₀ : Fin h → ZMod s := replaceDigit v i (v i - t₀)
  have hb₀_mem : b₀ ∈ zeroSumHyperplane h s := by
    rw [mem_zeroSumHyperplane_iff, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have herase : ∑ j ∈ Finset.univ.erase i, b₀ j = ∑ j ∈ Finset.univ.erase i, v j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      exact replaceDigit_of_ne v _ (Finset.ne_of_mem_erase hj)
    have hbi : b₀ i = v i - t₀ := replaceDigit_same v i _
    rw [hbi, herase]
    have hsum_v : v i + ∑ j ∈ Finset.univ.erase i, v j = t₀ :=
      Finset.add_sum_erase _ _ (Finset.mem_univ i)
    calc
      v i - t₀ + ∑ j ∈ Finset.univ.erase i, v j
          = (v i + ∑ j ∈ Finset.univ.erase i, v j) - t₀ := by ring
      _ = t₀ - t₀ := by rw [hsum_v]
      _ = 0 := sub_self t₀
  refine ⟨⟨⟨b₀, hb₀_mem⟩, t₀⟩, ?_, ?_⟩
  · simp [b₀]
  · rintro ⟨⟨b, hb⟩, t⟩ hbt
    have ht : t = t₀ := by
      have hsum : ∑ j : Fin h, replaceDigit b i (b i + t) j = ∑ j : Fin h, v j :=
        congrArg (fun w : Fin h → ZMod s ↦ ∑ j : Fin h, w j) hbt
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), replaceDigit_same] at hsum
      have herase : ∑ j ∈ Finset.univ.erase i, replaceDigit b i (b i + t) j =
          ∑ j ∈ Finset.univ.erase i, b j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        exact replaceDigit_of_ne b _ (Finset.ne_of_mem_erase hj)
      rw [herase] at hsum
      have hsum_b : b i + ∑ j ∈ Finset.univ.erase i, b j = 0 := by
        rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        exact hb
      calc
        t = (b i + ∑ j ∈ Finset.univ.erase i, b j) + t := by rw [hsum_b, zero_add]
        _ = (b i + t) + ∑ j ∈ Finset.univ.erase i, b j := by ring
        _ = t₀ := hsum
    subst ht
    have hb_eq : b = b₀ := by
      have hvi : v i = b i + t₀ := by
        have := congrFun hbt i
        simpa using this.symm
      have hbi : b i = v i - t₀ := eq_sub_of_add_eq hvi.symm
      calc
        b = replaceDigit b i (b i) := (replaceDigit_self b i).symm
        _ = replaceDigit (replaceDigit b i (b i + t₀)) i (v i - t₀) := by
            rw [replaceDigit_replaceDigit_same, hbi]
        _ = b₀ := by rw [hbt]
    exact Prod.ext (Subtype.ext hb_eq) rfl

/-- Equation (20) (`\label{Zhs}`): the sets $\{b(i; b_i \oplus t) : t \in \mathbb{Z}_s\}$ as $b$
ranges over $\Gamma(h, s)$ cover $\mathbb{Z}_s^h$. -/
theorem iUnion_zeroSumHyperplane_replaceDigit {h s : ℕ} (i : Fin h) :
    (⋃ (b ∈ zeroSumHyperplane h s) (t : ZMod s),
      ({replaceDigit b i (b i + t)} : Set (Fin h → ZMod s))) = Set.univ := by
  ext v
  simp only [Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  obtain ⟨⟨⟨b, hb⟩, t⟩, hbt, _⟩ := lemma_lmAs i v
  exact ⟨b, hb, t, hbt.symm⟩

end Papers.arxiv_2309_15668
