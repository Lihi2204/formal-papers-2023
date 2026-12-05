module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Barlag, Florian Chudigiewitsch,
   Sabrina Alexandra Gaube, "Logical Characterization of Algebraic Circuit Classes over Integral
   Domains", arXiv:2302.13764, https://arxiv.org/abs/2302.13764. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13764.RingSimulationsDefs
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.Finite.GaloisField

import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Computability.Circuit.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Order.PiLex

/-!
# Section 5 (`NC^i` Simulations and Negacyclic Ring Extensions `R[j_k]`)

This module formalizes the negacyclic ring extension `R[j_k]` and Theorem 5.2 of Timon Barlag,
Florian Chudigiewitsch, and Sabrina Alexandra Gaube, *"Logical Characterization of Algebraic
Circuit Classes over Integral Domains"* (`arXiv:2302.13764`):

* `NegCyclicRing R k`: the ring `R[j_k]` of `k`-tuples over `R` with componentwise addition and
  negacyclic multiplication `j^k = -1`, equipped with lexicographic linear order
  (`arxiv_ringcircs.tex:1737-1760`), together with `NegCyclicRing.equivAdjoinElemTwo`.
* **Theorem 5.2** (`\label{theorem:nc-sim}`, `arxiv_ringcircs.tex:1722-1760`):
  * `nc_simEq_finiteField` & `nc_simEq_galoisField`: `NC^i_{𝔽_p} =_sim NC^i_{𝔽_q}` for all prime
    powers `p, q` and all `i : ℕ`.
  * `nc_simEq_int_negCyclic`: `NC^i_ℤ =_sim NC^i_{ℤ[j_k]}` for all `k ≥ 1, i : ℕ`.
  * `nc_simEq_real_negCyclic`: `NC^i_ℝ =_sim NC^i_{ℝ[j_k]}` for all `k ≥ 1, i : ℕ`.
-/

namespace Papers.arxiv_2302_13764

open PaperLib PaperLib.OrderedRingCircuit Cslib Cslib.Circuits

universe u v

public section

/-! ## The Negacyclic Ring Extension `R[j_k]` (`j^k = -1`) -/

/-- Ring `R[j_k] = R[X] / (X^k + 1)` represented on `Fin k → R` with componentwise addition and
negacyclic convolution multiplication (`j^k = -1`, `arxiv_ringcircs.tex:1737-1760`). -/
@[ext]
structure NegCyclicRing (R : Type u) (k : ℕ) where
  /-- Coefficients `(x_0, x_1, ..., x_{k-1})` representing `∑_m x_m j^m`. -/
  coeff : Fin k → R

namespace NegCyclicRing

variable {R : Type u}

section RingStructure

variable [CommRing R]

/-- Additive zero in `NegCyclicRing R k`. -/
def zero (k : ℕ) : NegCyclicRing R k := ⟨fun _ => 0⟩

/-- Multiplicative unit `1` in `NegCyclicRing R k`. -/
def one (k : ℕ) : NegCyclicRing R k := ⟨fun i => if i.1 = 0 then 1 else 0⟩

/-- Componentwise addition in `NegCyclicRing R k`. -/
def add {k : ℕ} (x y : NegCyclicRing R k) : NegCyclicRing R k :=
  ⟨fun i => x.coeff i + y.coeff i⟩

/-- Componentwise negation in `NegCyclicRing R k`. -/
def neg {k : ℕ} (x : NegCyclicRing R k) : NegCyclicRing R k :=
  ⟨fun i => -x.coeff i⟩

/-- Negacyclic convolution multiplication (`j^k = -1`) in `NegCyclicRing R k`. -/
def mul {k : ℕ} (x y : NegCyclicRing R k) : NegCyclicRing R k :=
  ⟨fun ℓ =>
    ∑ u : Fin k, ∑ v : Fin k,
      if (u.1 + v.1) % k = ℓ.1 then
        (if u.1 + v.1 < k then (1 : R) else -1) * (x.coeff u * y.coeff v)
      else 0⟩

instance instZero (k : ℕ) : Zero (NegCyclicRing R k) := ⟨zero k⟩
instance instOne (k : ℕ) : One (NegCyclicRing R k) := ⟨one k⟩
instance instAdd (k : ℕ) : Add (NegCyclicRing R k) := ⟨add⟩
instance instNeg (k : ℕ) : Neg (NegCyclicRing R k) := ⟨neg⟩
instance instMul (k : ℕ) : Mul (NegCyclicRing R k) := ⟨mul⟩
instance instSMulNat (k : ℕ) : SMul ℕ (NegCyclicRing R k) := ⟨fun n a => ⟨fun i => n • a.coeff i⟩⟩
instance instSMulInt (k : ℕ) : SMul ℤ (NegCyclicRing R k) := ⟨fun n a => ⟨fun i => n • a.coeff i⟩⟩

@[simp] theorem zero_coeff {k : ℕ} (i : Fin k) : (0 : NegCyclicRing R k).coeff i = 0 := by rfl
@[simp] theorem one_coeff {k : ℕ} (i : Fin k) :
    (1 : NegCyclicRing R k).coeff i = if i.1 = 0 then 1 else 0 := by rfl
@[simp] theorem add_coeff {k : ℕ} (x y : NegCyclicRing R k) (i : Fin k) :
    (x + y).coeff i = x.coeff i + y.coeff i := by rfl
@[simp] theorem neg_coeff {k : ℕ} (x : NegCyclicRing R k) (i : Fin k) :
    (-x).coeff i = -x.coeff i := by rfl
theorem nsmul_coeff {k : ℕ} (n : ℕ) (x : NegCyclicRing R k) (i : Fin k) :
    (n • x).coeff i = n • x.coeff i := by rfl
theorem zsmul_coeff {k : ℕ} (n : ℤ) (x : NegCyclicRing R k) (i : Fin k) :
    (n • x).coeff i = n • x.coeff i := by rfl

theorem mul_coeff {k : ℕ} (x y : NegCyclicRing R k) (ℓ : Fin k) :
    (x * y).coeff ℓ =
      ∑ u : Fin k, ∑ v : Fin k,
        if (u.1 + v.1) % k = ℓ.1 then
          (if u.1 + v.1 < k then (1 : R) else -1) * (x.coeff u * y.coeff v)
        else 0 := by
  rfl

private theorem negOne_pow_div_eq_ite {k : ℕ} (u v : Fin k) :
    ((-1 : R) ^ ((u.1 + v.1) / k)) = if u.1 + v.1 < k then 1 else -1 := by
  by_cases h : u.1 + v.1 < k
  · have hd : (u.1 + v.1) / k = 0 := Nat.div_eq_of_lt h
    simp [h, hd]
  · have hlt : u.1 + v.1 < 2 * k := by omega
    have hge : k ≤ u.1 + v.1 := by omega
    have hpos : 0 < k := by omega
    have hd : (u.1 + v.1) / k = 1 := by
      have h1 : 1 * k ≤ u.1 + v.1 := by omega
      have h2 : u.1 + v.1 < (1 + 1) * k := by omega
      exact Nat.div_eq_of_lt_le h1 h2
    simp [h, hd]

private theorem mul_coeff_pow {k : ℕ} (x y : NegCyclicRing R k) (ℓ : Fin k) :
    (x * y).coeff ℓ =
      ∑ u : Fin k, ∑ v : Fin k,
        if (u.1 + v.1) % k = ℓ.1 then
          (-1 : R) ^ ((u.1 + v.1) / k) * (x.coeff u * y.coeff v)
        else 0 := by
  rw [mul_coeff]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [negOne_pow_div_eq_ite]

private theorem add_mod_div_ident {k : ℕ} (hk : 0 < k) (a b c : ℕ) :
    ((a + b) % k + c) % k = (a + b + c) % k ∧
      (a + b) / k + ((a + b) % k + c) / k = (a + b + c) / k := by
  have h1 := Nat.div_add_mod (a + b) k
  have h2 := Nat.div_add_mod ((a + b) % k + c) k
  have h3 := Nat.div_add_mod (a + b + c) k
  have hm2 := Nat.mod_lt ((a + b) % k + c) hk
  have hm3 := Nat.mod_lt (a + b + c) hk
  have hsum : k * ((a + b) / k + ((a + b) % k + c) / k) + ((a + b) % k + c) % k =
      k * ((a + b + c) / k) + (a + b + c) % k := by linarith
  have hq : (a + b) / k + ((a + b) % k + c) / k = (a + b + c) / k := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmul : k * ((a + b) / k + ((a + b) % k + c) / k) + k ≤ k * ((a + b + c) / k) := by
        rw [← mul_add_one]
        exact Nat.mul_le_mul_left k hlt
      omega
    · have hmul : k * ((a + b + c) / k) + k ≤ k * ((a + b) / k + ((a + b) % k + c) / k) := by
        rw [← mul_add_one]
        exact Nat.mul_le_mul_left k hgt
      omega
  exact ⟨by rw [hq] at hsum; omega, hq⟩

private theorem mul_assoc_coeff {k : ℕ} (x y z : NegCyclicRing R k) (ℓ : Fin k) :
    ((x * y) * z).coeff ℓ = (x * (y * z)).coeff ℓ := by
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; exact ℓ.elim0)
  have hL : ((x * y) * z).coeff ℓ =
      ∑ u : Fin k, ∑ v : Fin k, ∑ w : Fin k,
        if (u.1 + v.1 + w.1) % k = ℓ.1 then
          (-1 : R) ^ ((u.1 + v.1 + w.1) / k) * (x.coeff u * y.coeff v * z.coeff w)
        else 0 := by
    rw [mul_coeff_pow]
    have hstep : ∀ t w : Fin k,
        (if (t.1 + w.1) % k = ℓ.1 then
          (-1 : R) ^ ((t.1 + w.1) / k) * ((x * y).coeff t * z.coeff w)
        else 0) =
        ∑ u : Fin k, ∑ v : Fin k,
          if (t.1 + w.1) % k = ℓ.1 then
            (-1 : R) ^ ((t.1 + w.1) / k) *
              ((if (u.1 + v.1) % k = t.1 then
                  (-1 : R) ^ ((u.1 + v.1) / k) * (x.coeff u * y.coeff v)
                else 0) * z.coeff w)
          else 0 := fun t w => by
      by_cases hl : (t.1 + w.1) % k = ℓ.1
      · simp only [hl, ↓reduceIte, mul_coeff_pow, Finset.sum_mul, Finset.mul_sum]
      · simp [hl]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    calc ∑ w : Fin k, ∑ t : Fin k, ∑ u : Fin k, ∑ v : Fin k,
            (if (t.1 + w.1) % k = ℓ.1 then
              (-1 : R) ^ ((t.1 + w.1) / k) *
                ((if (u.1 + v.1) % k = t.1 then
                    (-1 : R) ^ ((u.1 + v.1) / k) * (x.coeff u * y.coeff v)
                  else 0) * z.coeff w)
            else 0)
        = ∑ w : Fin k, ∑ u : Fin k, ∑ v : Fin k, ∑ t : Fin k,
            (if (u.1 + v.1) % k = t.1 then
              if (t.1 + w.1) % k = ℓ.1 then
                (-1 : R) ^ ((u.1 + v.1) / k + (t.1 + w.1) / k) *
                  (x.coeff u * y.coeff v * z.coeff w)
              else 0
            else 0) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun t _ => ?_
          by_cases ht : (u.1 + v.1) % k = t.1
          · by_cases hl : (t.1 + w.1) % k = ℓ.1
            · simp only [ht, hl, ↓reduceIte, pow_add]; ring
            · simp [ht, hl]
          · simp [ht]
      _ = ∑ w : Fin k, ∑ u : Fin k, ∑ v : Fin k,
            (if (u.1 + v.1 + w.1) % k = ℓ.1 then
              (-1 : R) ^ ((u.1 + v.1 + w.1) / k) * (x.coeff u * y.coeff v * z.coeff w)
            else 0) := by
          refine Finset.sum_congr rfl fun w _ =>
            Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          let t₀ : Fin k := ⟨(u.1 + v.1) % k, Nat.mod_lt _ hk⟩
          rw [Finset.sum_eq_single t₀]
          · have hid := add_mod_div_ident hk u.1 v.1 w.1
            simp only [t₀, ↓reduceIte, hid.1, hid.2]
          · intro t _ ht
            have hne : (u.1 + v.1) % k ≠ t.1 := fun h => ht (Fin.ext h.symm)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ t₀) h
      _ = ∑ u : Fin k, ∑ v : Fin k, ∑ w : Fin k,
            (if (u.1 + v.1 + w.1) % k = ℓ.1 then
              (-1 : R) ^ ((u.1 + v.1 + w.1) / k) * (x.coeff u * y.coeff v * z.coeff w)
            else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
  have hR : (x * (y * z)).coeff ℓ =
      ∑ u : Fin k, ∑ v : Fin k, ∑ w : Fin k,
        if (u.1 + v.1 + w.1) % k = ℓ.1 then
          (-1 : R) ^ ((u.1 + v.1 + w.1) / k) * (x.coeff u * y.coeff v * z.coeff w)
        else 0 := by
    rw [mul_coeff_pow]
    have hstep : ∀ u t : Fin k,
        (if (u.1 + t.1) % k = ℓ.1 then
          (-1 : R) ^ ((u.1 + t.1) / k) * (x.coeff u * (y * z).coeff t)
        else 0) =
        ∑ v : Fin k, ∑ w : Fin k,
          if (u.1 + t.1) % k = ℓ.1 then
            (-1 : R) ^ ((u.1 + t.1) / k) *
              (x.coeff u * (if (v.1 + w.1) % k = t.1 then
                (-1 : R) ^ ((v.1 + w.1) / k) * (y.coeff v * z.coeff w)
              else 0))
          else 0 := fun u t => by
      by_cases hl : (u.1 + t.1) % k = ℓ.1
      · simp only [hl, ↓reduceIte, mul_coeff_pow, Finset.mul_sum]
      · simp [hl]
    simp_rw [hstep]
    refine Finset.sum_congr rfl fun u _ => ?_
    calc ∑ t : Fin k, ∑ v : Fin k, ∑ w : Fin k,
            (if (u.1 + t.1) % k = ℓ.1 then
              (-1 : R) ^ ((u.1 + t.1) / k) *
                (x.coeff u * (if (v.1 + w.1) % k = t.1 then
                  (-1 : R) ^ ((v.1 + w.1) / k) * (y.coeff v * z.coeff w)
                else 0))
            else 0)
        = ∑ v : Fin k, ∑ w : Fin k, ∑ t : Fin k,
            (if (v.1 + w.1) % k = t.1 then
              if (u.1 + t.1) % k = ℓ.1 then
                (-1 : R) ^ ((v.1 + w.1) / k + (u.1 + t.1) / k) *
                  (x.coeff u * y.coeff v * z.coeff w)
              else 0
            else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun t _ => ?_
          by_cases ht : (v.1 + w.1) % k = t.1
          · by_cases hl : (u.1 + t.1) % k = ℓ.1
            · simp only [ht, hl, ↓reduceIte, pow_add]; ring
            · simp [ht, hl]
          · simp [ht]
      _ = ∑ v : Fin k, ∑ w : Fin k,
            (if (u.1 + v.1 + w.1) % k = ℓ.1 then
              (-1 : R) ^ ((u.1 + v.1 + w.1) / k) * (x.coeff u * y.coeff v * z.coeff w)
            else 0) := by
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
          let t₀ : Fin k := ⟨(v.1 + w.1) % k, Nat.mod_lt _ hk⟩
          rw [Finset.sum_eq_single t₀]
          · have hid := add_mod_div_ident hk v.1 w.1 u.1
            have hcomm1 : u.1 + (v.1 + w.1) % k = (v.1 + w.1) % k + u.1 := Nat.add_comm _ _
            have hcomm2 : v.1 + w.1 + u.1 = u.1 + v.1 + w.1 := by omega
            simp only [t₀, ↓reduceIte, hcomm1, hid.1, hid.2, hcomm2]
          · intro t _ ht
            have hne : (v.1 + w.1) % k ≠ t.1 := fun h => ht (Fin.ext h.symm)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ t₀) h
  rw [hL, hR]

instance instCommRing (k : ℕ) : CommRing (NegCyclicRing R k) where
  add := (· + ·)
  add_assoc a b c := by ext i; simp [add_assoc]
  zero := 0
  zero_add a := by ext i; simp
  add_zero a := by ext i; simp
  nsmul := (· • ·)
  nsmul_zero a := by ext i; simp [nsmul_coeff]
  nsmul_succ n a := by ext i; simp [nsmul_coeff, add_mul, one_mul]
  neg := Neg.neg
  zsmul := (· • ·)
  zsmul_zero' a := by ext i; simp [zsmul_coeff]
  zsmul_succ' n a := by ext i; simp [zsmul_coeff, add_mul, one_mul]
  zsmul_neg' n a := by ext i; simp [zsmul_coeff, Int.negSucc_eq]; ring
  neg_add_cancel a := by ext i; simp
  add_comm a b := by ext i; simp [add_comm]
  mul := (· * ·)
  left_distrib a b c := by
    ext ℓ
    simp only [mul_coeff, add_coeff]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  right_distrib a b c := by
    ext ℓ
    simp only [mul_coeff, add_coeff]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  zero_mul a := by ext ℓ; simp [mul_coeff]
  mul_zero a := by ext ℓ; simp [mul_coeff]
  mul_assoc a b c := by ext ℓ; exact mul_assoc_coeff a b c ℓ
  one := 1
  one_mul a := by
    ext ℓ
    have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; exact ℓ.elim0)
    rw [mul_coeff]
    rw [Finset.sum_eq_single (⟨0, hk⟩ : Fin k)]
    · rw [Finset.sum_eq_single ℓ]
      · simp [Nat.mod_eq_of_lt ℓ.2, ℓ.2]
      · intro v _ hv
        have hne : v.1 % k ≠ ℓ.1 := by
          rw [Nat.mod_eq_of_lt v.2]
          exact fun h => hv (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ ℓ) h
    · intro u _ hu
      refine Finset.sum_eq_zero fun v _ => ?_
      have hu0 : u.1 ≠ 0 := fun h => hu (Fin.ext h)
      simp [hu0]
    · intro h; exact absurd (Finset.mem_univ (⟨0, hk⟩ : Fin k)) h
  mul_one a := by
    ext ℓ
    have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; exact ℓ.elim0)
    rw [mul_coeff]
    rw [Finset.sum_eq_single ℓ]
    · rw [Finset.sum_eq_single (⟨0, hk⟩ : Fin k)]
      · simp [Nat.mod_eq_of_lt ℓ.2, ℓ.2]
      · intro v _ hv
        have hv0 : v.1 ≠ 0 := fun h => hv (Fin.ext h)
        simp [hv0]
      · intro h; exact absurd (Finset.mem_univ (⟨0, hk⟩ : Fin k)) h
    · intro u _ hu
      refine Finset.sum_eq_zero fun v _ => ?_
      by_cases hv : v.1 = 0
      · have hne : (u.1 + v.1) % k ≠ ℓ.1 := by
          rw [hv, add_zero, Nat.mod_eq_of_lt u.2]
          exact fun h => hu (Fin.ext h)
        simp [hne]
      · simp [hv]
    · intro h; exact absurd (Finset.mem_univ ℓ) h
  mul_comm a b := by
    ext ℓ
    simp only [mul_coeff]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    have hc : u.1 + v.1 = v.1 + u.1 := Nat.add_comm _ _
    simp only [hc, mul_comm (a.coeff v)]

instance instNontrivial [Nontrivial R] {k : ℕ} [NeZero k] : Nontrivial (NegCyclicRing R k) := by
  refine ⟨0, 1, fun h => ?_⟩
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have h0 := congrArg (fun x : NegCyclicRing R k => x.coeff ⟨0, hk⟩) h
  simp at h0

end RingStructure

section RingHoms

/-- Canonical ring embedding `R →+* R[j_k]` sending `r` to `(r, 0, ..., 0)`. -/
def ofBase (R : Type u) [CommRing R] {k : ℕ} (hk : 0 < k) : R →+* NegCyclicRing R k where
  toFun r := ⟨fun i => if i.1 = 0 then r else 0⟩
  map_one' := rfl
  map_mul' a b := by
    ext ℓ
    rw [mul_coeff]
    rw [Finset.sum_eq_single (⟨0, hk⟩ : Fin k)]
    · rw [Finset.sum_eq_single (⟨0, hk⟩ : Fin k)]
      · by_cases hℓ : ℓ.1 = 0
        · simp [hℓ, hk]
        · simp [hℓ, Ne.symm hℓ]
      · intro v _ hv
        have hv0 : v.1 ≠ 0 := fun h => hv (Fin.ext h)
        simp [hv0]
      · intro h; exact absurd (Finset.mem_univ (⟨0, hk⟩ : Fin k)) h
    · intro u _ hu
      refine Finset.sum_eq_zero fun v _ => ?_
      have hu0 : u.1 ≠ 0 := fun h => hu (Fin.ext h)
      simp [hu0]
    · intro h; exact absurd (Finset.mem_univ (⟨0, hk⟩ : Fin k)) h
  map_zero' := by ext i; change (if i.1 = 0 then (0 : R) else 0) = 0; simp
  map_add' a b := by
    ext i
    change (if i.1 = 0 then a + b else 0) = (if i.1 = 0 then a else 0) + (if i.1 = 0 then b else 0)
    split_ifs <;> simp

@[simp] theorem ofBase_coeff {R : Type u} [CommRing R] {k : ℕ} (hk : 0 < k) (r : R) (i : Fin k) :
    (ofBase R hk r).coeff i = if i.1 = 0 then r else 0 := by
  rfl

theorem ofBase_injective {R : Type u} [CommRing R] {k : ℕ} (hk : 0 < k) :
    Function.Injective (ofBase R hk) := by
  intro a b h
  have h0 := congrArg (fun x : NegCyclicRing R k => x.coeff ⟨0, hk⟩) h
  simpa using h0

/-- Functorial ring homomorphism `R₁[j_k] →+* R₂[j_k]` induced by `φ : R₁ →+* R₂`. -/
def map {R₁ : Type u} {R₂ : Type v} [CommRing R₁] [CommRing R₂]
    (φ : R₁ →+* R₂) (k : ℕ) : NegCyclicRing R₁ k →+* NegCyclicRing R₂ k where
  toFun x := ⟨fun i => φ (x.coeff i)⟩
  map_one' := by
    ext i
    change φ (if i.1 = 0 then 1 else 0) = if i.1 = 0 then 1 else 0
    split_ifs <;> simp
  map_mul' x y := by
    ext ℓ
    simp only [mul_coeff, map_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

theorem map_injective {R₁ : Type u} {R₂ : Type v} [CommRing R₁] [CommRing R₂]
    {φ : R₁ →+* R₂} (hφ : Function.Injective φ) (k : ℕ) :
    Function.Injective (map φ k) := by
  intro x y h
  ext i
  exact hφ (congrArg (fun z : NegCyclicRing R₂ k => z.coeff i) h)

/-- `NegCyclicRing R 2` is canonically ring-isomorphic to `AdjoinElemTwo R (-1)`
(Definition 2.8, `R[j_2] = R[i]`). -/
def equivAdjoinElemTwo (R : Type u) [CommRing R] : NegCyclicRing R 2 ≃+* AdjoinElemTwo R (-1) where
  toFun x := ⟨x.coeff 0, x.coeff 1⟩
  invFun z := ⟨![z.re, z.im]⟩
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv z := by ext <;> rfl
  map_mul' x y := by
    ext
    · simp [mul_coeff, Fin.sum_univ_two]
    · simp [mul_coeff, Fin.sum_univ_two]
  map_add' x y := by ext <;> simp

/-- The adjoined element `j` in `NegCyclicRing R k` (`k ≥ 2`). -/
def gen {R : Type u} [CommRing R] (k : ℕ) : NegCyclicRing R k :=
  ⟨fun i => if i.1 = 1 then 1 else 0⟩

@[simp] theorem gen_coeff {R : Type u} [CommRing R] (k : ℕ) (i : Fin k) :
    (gen (R := R) k).coeff i = if i.1 = 1 then 1 else 0 := by
  rfl

/-- In `NegCyclicRing R k`, summation acts coordinatewise. -/
theorem coeff_sum_fin {R : Type u} [CommRing R] {k : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → NegCyclicRing R k) (ℓ : Fin k) :
    (∑ i ∈ s, f i).coeff ℓ = ∑ i ∈ s, (f i).coeff ℓ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

end RingHoms

section LexOrder

/-- Lexicographic linear order on `NegCyclicRing R k` induced by `R`'s linear order
(`arxiv_ringcircs.tex:1683`). -/
noncomputable instance instLinearOrder [LinearOrder R] (k : ℕ) :
    LinearOrder (NegCyclicRing R k) :=
  LinearOrder.lift' (fun x : NegCyclicRing R k => toLex x.coeff) fun _ _ h => by
    ext i
    exact congrFun (ofLex.congr_arg h) i

theorem lt_iff_lex [LinearOrder R] {k : ℕ} (x y : NegCyclicRing R k) :
    x < y ↔ ∃ r : Fin k, (∀ t : Fin k, t < r → x.coeff t = y.coeff t) ∧ x.coeff r < y.coeff r :=
  Iff.rfl

theorem ofBase_lt_iff [CommRing R] [LinearOrder R] {k : ℕ} (hk : 0 < k) (a b : R) :
    ofBase R hk a < ofBase R hk b ↔ a < b := by
  rw [lt_iff_lex]
  constructor
  · rintro ⟨r, _, hr⟩
    rw [ofBase_coeff, ofBase_coeff] at hr
    by_cases hr0 : r.1 = 0
    · simpa [hr0] using hr
    · simp [hr0] at hr
  · intro hab
    refine ⟨⟨0, hk⟩, fun t ht => absurd ht (Nat.not_lt_zero t.1), ?_⟩
    simpa [ofBase_coeff] using hab

theorem zero_lt_one_lex [CommRing R] [LinearOrder R] {k : ℕ} (hk : 0 < k) (h01 : (0 : R) < 1) :
    (0 : NegCyclicRing R k) < 1 := by
  simpa only [map_zero, map_one] using (ofBase_lt_iff hk 0 1).mpr h01

theorem map_lt_iff {R₁ : Type u} {R₂ : Type v} [CommRing R₁] [LinearOrder R₁]
    [CommRing R₂] [LinearOrder R₂] {φ : R₁ →+* R₂} (hφ : ∀ a b, a < b ↔ φ a < φ b)
    (hinj : Function.Injective φ) {k : ℕ} (x y : NegCyclicRing R₁ k) :
    x < y ↔ map φ k x < map φ k y := by
  rw [lt_iff_lex, lt_iff_lex]
  refine exists_congr fun r => and_congr ?_ (hφ _ _)
  refine forall_congr' fun t => imp_congr_right fun _ => ?_
  exact ⟨fun h => congrArg φ h, fun h => hinj h⟩

end LexOrder

end NegCyclicRing

/-! ## Fan-In-2 Circuit Combinators for Constant-Size Folds and Powers -/

section FanInTwoHelpers

private def powCirc {R : Type u} [One R] {n : ℕ} (C : AlgebraicCircuit R n 1) :
    ℕ → AlgebraicCircuit R n 1
  | 0 => constCirc n 1
  | d + 1 => mulCirc C (powCirc C d)

private theorem eval_powCirc {R : Type u} [CommRing R] [LT R] {n : ℕ}
    (C : AlgebraicCircuit R n 1) (d : ℕ) (x : Fin n → R) :
    (powCirc C d).eval (algInterpretation R) x 0 =
      (C.eval (algInterpretation R) x 0) ^ d := by
  induction d with
  | zero => simp [powCirc, eval_constCirc]
  | succ d ih => simp [powCirc, eval_mulCirc, ih, pow_succ']

private theorem depth_powCirc_le {R : Type u} [One R] {n D : ℕ} (C : AlgebraicCircuit R n 1)
    (hD : C.depth ≤ D) :
    ∀ d : ℕ, (powCirc C d).depth ≤ D + d + 1
  | 0 => by simp [powCirc, depth_constCirc]
  | d + 1 =>
    depth_mulCirc_le C (powCirc C d) (hD.trans (by omega)) (depth_powCirc_le C hD d)

private theorem size_powCirc_le {R : Type u} [One R] {n : ℕ} (C : AlgebraicCircuit R n 1) :
    ∀ d : ℕ, (powCirc C d).size ≤ d * (C.size + 1) + 1
  | 0 => by simp [powCirc, size_constCirc]
  | d + 1 => by
    have ih := size_powCirc_le C d
    rw [powCirc, size_mulCirc, add_mul, one_mul]
    omega

private theorem fanIn_powCirc {R : Type u} [One R] {n : ℕ} (C : AlgebraicCircuit R n 1)
    (hF : C.FanInAtMost 2) :
    ∀ d : ℕ, (powCirc C d).FanInAtMost 2
  | 0 => fanIn_constCirc _ _ _
  | d + 1 => fanIn_mulCirc C (powCirc C d) hF (fanIn_powCirc C hF d) le_rfl

private def foldAddCirc {R : Type u} [Zero R] {n : ℕ} :
    List (AlgebraicCircuit R n 1) → AlgebraicCircuit R n 1
  | [] => constCirc n 0
  | c :: cs => addCirc c (foldAddCirc cs)

private theorem eval_foldAddCirc {R : Type u} [CommRing R] [LT R] {n : ℕ}
    (l : List (AlgebraicCircuit R n 1)) (x : Fin n → R) :
    (foldAddCirc l).eval (algInterpretation R) x 0 =
      (l.map fun c => c.eval (algInterpretation R) x 0).sum := by
  induction l with
  | nil => simp [foldAddCirc, eval_constCirc]
  | cons c cs ih => simp [foldAddCirc, eval_addCirc, ih]

private theorem depth_foldAddCirc_le {R : Type u} [Zero R] {n D : ℕ} :
    ∀ (l : List (AlgebraicCircuit R n 1)), (∀ c ∈ l, c.depth ≤ D) →
      (foldAddCirc l).depth ≤ D + l.length + 1
  | [], _ => by simp [foldAddCirc, depth_constCirc]
  | c :: cs, hD => by
    have hc := hD c (by simp)
    have hcs := depth_foldAddCirc_le cs (fun c' hc' => hD c' (by simp [hc']))
    exact (depth_addCirc_le c (foldAddCirc cs) (hc.trans (by omega)) hcs).trans (by simp)

private theorem size_foldAddCirc_le {R : Type u} [Zero R] {n S : ℕ} :
    ∀ (l : List (AlgebraicCircuit R n 1)), (∀ c ∈ l, c.size ≤ S) →
      (foldAddCirc l).size ≤ l.length * (S + 1) + 1
  | [], _ => by simp [foldAddCirc, size_constCirc]
  | c :: cs, hS => by
    have hc := hS c (by simp)
    have hcs := size_foldAddCirc_le cs (fun c' hc' => hS c' (by simp [hc']))
    rw [foldAddCirc, size_addCirc, List.length_cons, add_mul, one_mul]
    omega

private theorem fanIn_foldAddCirc {R : Type u} [Zero R] {n : ℕ} :
    ∀ (l : List (AlgebraicCircuit R n 1)), (∀ c ∈ l, c.FanInAtMost 2) →
      (foldAddCirc l).FanInAtMost 2
  | [], _ => fanIn_constCirc _ _ _
  | c :: cs, hF =>
    fanIn_addCirc c (foldAddCirc cs) (hF c (by simp))
      (fanIn_foldAddCirc cs (fun c' hc' => hF c' (by simp [hc']))) le_rfl

private def foldMulCirc {R : Type u} [One R] {n : ℕ} :
    List (AlgebraicCircuit R n 1) → AlgebraicCircuit R n 1
  | [] => constCirc n 1
  | c :: cs => mulCirc c (foldMulCirc cs)

private theorem eval_foldMulCirc {R : Type u} [CommRing R] [LT R] {n : ℕ}
    (l : List (AlgebraicCircuit R n 1)) (x : Fin n → R) :
    (foldMulCirc l).eval (algInterpretation R) x 0 =
      (l.map fun c => c.eval (algInterpretation R) x 0).prod := by
  induction l with
  | nil => simp [foldMulCirc, eval_constCirc]
  | cons c cs ih => simp [foldMulCirc, eval_mulCirc, ih]

private theorem depth_foldMulCirc_le {R : Type u} [One R] {n D : ℕ} :
    ∀ (l : List (AlgebraicCircuit R n 1)), (∀ c ∈ l, c.depth ≤ D) →
      (foldMulCirc l).depth ≤ D + l.length + 1
  | [], _ => by simp [foldMulCirc, depth_constCirc]
  | c :: cs, hD => by
    have hc := hD c (by simp)
    have hcs := depth_foldMulCirc_le cs (fun c' hc' => hD c' (by simp [hc']))
    exact (depth_mulCirc_le c (foldMulCirc cs) (hc.trans (by omega)) hcs).trans (by simp)

private theorem size_foldMulCirc_le {R : Type u} [One R] {n S : ℕ} :
    ∀ (l : List (AlgebraicCircuit R n 1)), (∀ c ∈ l, c.size ≤ S) →
      (foldMulCirc l).size ≤ l.length * (S + 1) + 1
  | [], _ => by simp [foldMulCirc, size_constCirc]
  | c :: cs, hS => by
    have hc := hS c (by simp)
    have hcs := size_foldMulCirc_le cs (fun c' hc' => hS c' (by simp [hc']))
    rw [foldMulCirc, size_mulCirc, List.length_cons, add_mul, one_mul]
    omega

private theorem fanIn_foldMulCirc {R : Type u} [One R] {n : ℕ} :
    ∀ (l : List (AlgebraicCircuit R n 1)), (∀ c ∈ l, c.FanInAtMost 2) →
      (foldMulCirc l).FanInAtMost 2
  | [], _ => fanIn_constCirc _ _ _
  | c :: cs, hF =>
    fanIn_mulCirc c (foldMulCirc cs) (hF c (by simp))
      (fanIn_foldMulCirc cs (fun c' hc' => hF c' (by simp [hc']))) le_rfl

private theorem eval_foldAddCirc_finset {R : Type u} [CommRing R] [LT R] {n : ℕ} {α : Type*}
    (S : Finset α) (cs : α → AlgebraicCircuit R n 1) (x : Fin n → R) :
    (foldAddCirc (S.toList.map cs)).eval (algInterpretation R) x 0 =
      ∑ a ∈ S, (cs a).eval (algInterpretation R) x 0 := by
  rw [eval_foldAddCirc, List.map_map]
  change (S.toList.map (fun a => (cs a).eval (algInterpretation R) x 0)).sum = _
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

private theorem eval_foldMulCirc_finset {R : Type u} [CommRing R] [LT R] {n : ℕ} {α : Type*}
    (S : Finset α) (cs : α → AlgebraicCircuit R n 1) (x : Fin n → R) :
    (foldMulCirc (S.toList.map cs)).eval (algInterpretation R) x 0 =
      ∏ a ∈ S, (cs a).eval (algInterpretation R) x 0 := by
  rw [eval_foldMulCirc, List.map_map]
  change (S.toList.map (fun a => (cs a).eval (algInterpretation R) x 0)).prod = _
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

end FanInTwoHelpers

/-! ## Theorem 5.2(1): Simulation Equivalence of All Finite Fields in `NC^i` -/

private theorem nc_simSub_finiteField {F₁ : Type u} {F₂ : Type v}
    [Field F₁] [Finite F₁] [LT F₁] [Field F₂] [Finite F₂] [LT F₂] (i : ℕ) :
    SimSub (NCRing F₁ i) (NCRing F₂ i) := by
  classical
  have _ : Fintype F₁ := Fintype.ofFinite F₁
  have _ : Fintype F₂ := Fintype.ofFinite F₂
  let q : ℕ := Fintype.card F₂
  have hq : 2 ≤ q := Fintype.one_lt_card
  let m : ℕ := max 1 (Fintype.card F₁)
  have hm : 0 < m := by dsimp only [m]; omega
  have hcard : Fintype.card F₁ ≤ Fintype.card (Fin m → F₂) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    have h1 : Fintype.card F₁ ≤ m := le_max_right _ _
    have h2 : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
    have h3 : 2 ^ m ≤ q ^ m := Nat.pow_le_pow_left hq m
    exact h1.trans (h2.trans h3)
  obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le hcard
  let Inv : (Fin m → F₂) → Prop := fun v => ∃ a : F₁, v = enc a
  let dec : (Fin m → F₂) → F₁ := Function.invFun enc
  have hDecEnc : ∀ a : F₁, dec (enc a) = a := Function.leftInverse_invFun enc.injective
  -- Point-indicator circuit on `d` wires over `F₂`: outputs `1` iff `u = v₀`, else `0`.
  let indCirc : ∀ {d : ℕ} (v₀ : Fin d → F₂), AlgebraicCircuit F₂ d 1 := fun {d} v₀ =>
    foldMulCirc (List.ofFn fun p : Fin d =>
      notCirc (powCirc (addCirc (inputCirc F₂ d p) (constCirc d (-(v₀ p)))) (q - 1)))
  have hIndEval : ∀ {d : ℕ} (v₀ u : Fin d → F₂),
      (indCirc v₀).eval (algInterpretation F₂) u 0 = if u = v₀ then 1 else 0 := by
    intro d v₀ u
    simp only [indCirc, eval_foldMulCirc, List.map_ofFn, List.prod_ofFn]
    have hfac : ∀ p : Fin d,
        (notCirc (powCirc (addCirc (inputCirc F₂ d p) (constCirc d (-(v₀ p)))) (q - 1))).eval
          (algInterpretation F₂) u 0 = if u p = v₀ p then 1 else 0 := by
      intro p
      rw [eval_notCirc, eval_powCirc, eval_addCirc, eval_inputCirc, eval_constCirc,
        ← sub_eq_add_neg]
      by_cases hp : u p = v₀ p
      · have hq1 : q - 1 ≠ 0 := by omega
        simp [hp, zero_pow hq1]
      · have hne : u p - v₀ p ≠ 0 := sub_ne_zero.mpr hp
        have hpow : (u p - v₀ p) ^ (q - 1) = 1 := FiniteField.pow_card_sub_one_eq_one _ hne
        simp [hp, hpow]
    simp_rw [Function.comp_def, hfac]
    by_cases huv : u = v₀
    · subst huv; simp
    · simp only [huv, ↓reduceIte]
      have hex : ∃ p : Fin d, u p ≠ v₀ p := by
        by_contra hall
        push Not at hall
        exact huv (funext hall)
      obtain ⟨p₀, hp₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ p₀) (by simp [hp₀])
  have hIndDepth : ∀ {d : ℕ} (v₀ : Fin d → F₂), (indCirc v₀).depth ≤ q + d + 8 := by
    intro d v₀
    refine (depth_foldMulCirc_le (D := q + 7) _ fun c hc => ?_).trans (by simp; omega)
    obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hc
    have hsub : (addCirc (inputCirc F₂ d p) (constCirc d (-(v₀ p)))).depth ≤ 2 :=
      depth_addCirc_le _ _ (by rw [depth_inputCirc]; omega) (by rw [depth_constCirc])
    have hpow := depth_powCirc_le _ hsub (q - 1)
    exact (depth_notCirc_le _ hpow).trans (by omega)
  have hIndSize : ∀ {d : ℕ} (v₀ : Fin d → F₂), (indCirc v₀).size ≤ d * (5 * q + 10) + 1 := by
    intro d v₀
    refine (size_foldMulCirc_le (S := 5 * q + 9) _ fun c hc => ?_).trans (by simp)
    obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hc
    have hsub : (addCirc (inputCirc F₂ d p) (constCirc d (-(v₀ p)))).size = 2 := by
      simp [size_addCirc, size_inputCirc, size_constCirc]
    have hpow := size_powCirc_le (addCirc (inputCirc F₂ d p) (constCirc d (-(v₀ p)))) (q - 1)
    rw [hsub] at hpow
    rw [size_notCirc]
    omega
  have hIndFan : ∀ {d : ℕ} (v₀ : Fin d → F₂), (indCirc v₀).FanInAtMost 2 := by
    intro d v₀
    refine fanIn_foldMulCirc _ fun c hc => ?_
    obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hc
    refine fanIn_notCirc _ (fanIn_powCirc _ ?_ _) le_rfl
    exact fanIn_addCirc _ _ (fanIn_inputCirc _ _ _ _) (fanIn_constCirc _ _ _) le_rfl
  let C_out : AlgebraicCircuit F₂ m 1 := indCirc (enc 1)
  have hOutBool : ∀ v, C_out.eval (algInterpretation F₂) v 0 = 0 ∨
      C_out.eval (algInterpretation F₂) v 0 = 1 := fun v => by
    rw [hIndEval]
    split_ifs <;> simp
  have hOut0 : ∀ v, Inv v → dec v = 0 → C_out.eval (algInterpretation F₂) v 0 = 0 := by
    rintro v ⟨a, rfl⟩ ha
    have ha0 : a = 0 := (hDecEnc a).symm.trans ha
    subst ha0
    rw [hIndEval]
    have hne : enc 0 ≠ enc 1 := fun h => zero_ne_one (enc.injective h)
    simp [hne]
  have hOut1 : ∀ v, Inv v → dec v = 1 → C_out.eval (algInterpretation F₂) v 0 = 1 := by
    rintro v ⟨a, rfl⟩ ha
    have ha1 : a = 1 := (hDecEnc a).symm.trans ha
    subst ha1
    rw [hIndEval]
    simp
  let gadget : (op : AlgOp F₁) → AlgebraicCircuit F₂ (op.arity * m) m := fun op =>
    if h : op.arity ≤ 2 then
      Circuit.pi fun s : Fin m =>
        foldAddCirc ((Finset.univ : Finset (Fin op.arity → F₁)).toList.map fun a =>
          mulCirc (constCirc (op.arity * m) (enc (algInterpretation F₁ op a) s))
            (indCirc fun p : Fin (op.arity * m) =>
              enc (a (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2))
    else
      Circuit.pi fun _ : Fin m => constCirc (op.arity * m) 0
  let N_tab : ℕ := (Fintype.card F₁) ^ 2 + 1
  let D_gate : ℕ := (q + 2 * m + 9) + N_tab + 1
  let S_gate : ℕ := m * (N_tab * ((2 * m * (5 * q + 10) + 4) + 1) + 1)
  refine simSub_NC_of_gate_compiler hm enc Inv dec (fun a => ⟨a, rfl⟩) hDecEnc
    C_out hOutBool hOut0 hOut1 (hIndFan (enc 1)) gadget D_gate S_gate
    (fun op hop => ?_) (fun op hop => ?_) (fun op hop => ?_) (fun op hop u hu => ?_) i
  · simp only [gadget, hop, ↓reduceDIte]
    refine Circuit.depth_pi_le _ fun s => ?_
    have hlen : ((Finset.univ : Finset (Fin op.arity → F₁)).toList.map
        (fun a : Fin op.arity → F₁ =>
          mulCirc (constCirc (op.arity * m) (enc (algInterpretation F₁ op a) s))
            (indCirc fun p : Fin (op.arity * m) =>
              enc (a (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2))).length ≤ N_tab := by
      simp only [List.length_map, Finset.length_toList, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, N_tab]
      have hpos : 1 ≤ Fintype.card F₁ := Fintype.card_pos
      exact (Nat.pow_le_pow_right hpos hop).trans (Nat.le_succ _)
    have hD := depth_foldAddCirc_le (D := q + 2 * m + 9)
      ((Finset.univ : Finset (Fin op.arity → F₁)).toList.map fun a =>
        mulCirc (constCirc (op.arity * m) (enc (algInterpretation F₁ op a) s))
          (indCirc fun p : Fin (op.arity * m) =>
            enc (a (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2))
      (fun c hc => by
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
        refine depth_mulCirc_le _ _ (by rw [depth_constCirc]; omega) ?_
        have h1 := hIndDepth (fun p : Fin (op.arity * m) =>
          enc (a (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2)
        have h2 : op.arity * m ≤ 2 * m := Nat.mul_le_mul_right m hop
        omega)
    exact hD.trans (by dsimp only [D_gate]; omega)
  · simp only [gadget, hop, ↓reduceDIte, Circuit.size_pi]
    have hterm : ∀ s : Fin m,
        (foldAddCirc ((Finset.univ : Finset (Fin op.arity → F₁)).toList.map fun a =>
          mulCirc (constCirc (op.arity * m) (enc (algInterpretation F₁ op a) s))
            (indCirc fun p : Fin (op.arity * m) =>
              enc (a (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2))).size ≤
          N_tab * ((2 * m * (5 * q + 10) + 4) + 1) + 1 := by
      intro s
      have hlen : ((Finset.univ : Finset (Fin op.arity → F₁)).toList.map
          (fun a : Fin op.arity → F₁ =>
            mulCirc (constCirc (op.arity * m) (enc (algInterpretation F₁ op a) s))
              (indCirc fun p : Fin (op.arity * m) =>
                enc (a (finProdFinEquiv.symm p).1)
                  (finProdFinEquiv.symm p).2))).length ≤ N_tab := by
        simp only [List.length_map, Finset.length_toList, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, N_tab]
        have hpos : 1 ≤ Fintype.card F₁ := Fintype.card_pos
        exact (Nat.pow_le_pow_right hpos hop).trans (Nat.le_succ _)
      have hS := size_foldAddCirc_le (S := 2 * m * (5 * q + 10) + 4)
        ((Finset.univ : Finset (Fin op.arity → F₁)).toList.map fun a =>
          mulCirc (constCirc (op.arity * m) (enc (algInterpretation F₁ op a) s))
            (indCirc fun p : Fin (op.arity * m) =>
              enc (a (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2))
        (fun c hc => by
          obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
          rw [size_mulCirc, size_constCirc]
          have h1 := hIndSize (fun p : Fin (op.arity * m) =>
            enc (a (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2)
          have h2 : op.arity * m ≤ 2 * m := Nat.mul_le_mul_right m hop
          have h3 : op.arity * m * (5 * q + 10) ≤ 2 * m * (5 * q + 10) :=
            Nat.mul_le_mul_right _ h2
          omega)
      exact hS.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen) 1)
    calc (∑ s : Fin m, _)
        ≤ ∑ _ : Fin m, (N_tab * ((2 * m * (5 * q + 10) + 4) + 1) + 1) :=
          Finset.sum_le_sum fun s _ => hterm s
      _ = S_gate := by simp [S_gate]
  · simp only [gadget, hop, ↓reduceDIte]
    refine Circuit.fanInAtMost_pi fun s => fanIn_foldAddCirc _ fun c hc => ?_
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
    exact fanIn_mulCirc _ _ (fanIn_constCirc _ _ _) (hIndFan _) le_rfl
  · choose xs hxs using hu
    have hdecXs : (fun a : Fin op.arity => dec (fun r => u (finProdFinEquiv (a, r)))) = xs := by
      funext a; rw [hxs a, hDecEnc]
    have huEq : u = fun p : Fin (op.arity * m) =>
        enc (xs (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2 := by
      funext p
      have h1 := congrFun (hxs (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2
      rw [Equiv.apply_symm_apply] at h1
      exact h1
    have hEval : (gadget op).eval (algInterpretation F₂) u =
        enc (algInterpretation F₁ op xs) := by
      funext s
      simp only [gadget, hop, ↓reduceDIte, Circuit.eval_pi]
      rw [eval_foldAddCirc_finset]
      rw [Finset.sum_eq_single xs]
      · simp [eval_mulCirc, eval_constCirc, hIndEval, huEq]
      · intro a _ ha
        rw [eval_mulCirc, eval_constCirc, hIndEval, huEq]
        have hne : (fun p : Fin (op.arity * m) =>
            enc (xs (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2) ≠
            fun p => enc (a (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2 := by
          intro heq
          apply ha
          funext j
          apply enc.injective
          funext r
          have := congrFun heq (finProdFinEquiv (j, r))
          rw [Equiv.symm_apply_apply] at this
          exact this.symm
        simp only [hne, ↓reduceIte, mul_zero]
      · intro h; exact absurd (Finset.mem_univ xs) h
    refine ⟨⟨algInterpretation F₁ op xs, hEval⟩, ?_⟩
    rw [hEval, hDecEnc, hdecXs]

/-- **Theorem 5.2(1)** (`\label{theorem:nc-sim}`, `arxiv_ringcircs.tex:1725`): any two finite
fields `F₁, F₂` (with arbitrary order relations `<`) are simulation-equivalent in `NC^i` for
every `i : ℕ`. -/
theorem nc_simEq_finiteField {F₁ : Type u} {F₂ : Type v}
    [Field F₁] [Finite F₁] [LT F₁] [Field F₂] [Finite F₂] [LT F₂] (i : ℕ) :
    SimEq (NCRing F₁ i) (NCRing F₂ i) :=
  simEq_iff.mpr ⟨nc_simSub_finiteField i, nc_simSub_finiteField i⟩

/-- **Theorem 5.2(1) specialized to `GaloisField`** (`arxiv_ringcircs.tex:1725`):
`NC^i_{𝔽_{p^a}} =_sim NC^i_{𝔽_{q^b}}` for all primes `p, q`, exponents `a, b ≠ 0`, and `i : ℕ`. -/
theorem nc_simEq_galoisField (p q a b : ℕ) [Fact p.Prime] [Fact q.Prime]
    (ha : a ≠ 0) (hb : b ≠ 0) [LT (GaloisField p a)] [LT (GaloisField q b)] (i : ℕ) :
    SimEq (NCRing (GaloisField p a) i) (NCRing (GaloisField q b) i) := by
  have _ : NeZero a := ⟨ha⟩
  have _ : NeZero b := ⟨hb⟩
  exact nc_simEq_finiteField i

/-! ## Theorem 5.2(2) & (3): `NC^i_R =_sim NC^i_{R[j_k]}` for `ℤ` and `ℝ` -/

/-- General `NC^i` simulation `R[j_k] ⊆_sim R` over any linearly ordered commutative ring with
`0 < 1` (`arxiv_ringcircs.tex:1737-1760`). -/
theorem nc_simSub_negCyclic_base (R : Type u) [CommRing R] [LinearOrder R] [Nontrivial R]
    (h01 : (0 : R) < 1) {k : ℕ} (hk : 0 < k) (i : ℕ) :
    SimSub (NCRing (NegCyclicRing R k) i) (NCRing R i) := by
  classical
  let enc : NegCyclicRing R k ↪ (Fin k → R) :=
    ⟨NegCyclicRing.coeff, fun _ _ h => NegCyclicRing.ext h⟩
  let Inv : (Fin k → R) → Prop := fun _ => True
  let dec : (Fin k → R) → NegCyclicRing R k := NegCyclicRing.mk
  let C_out : AlgebraicCircuit R k 1 := signCirc (inputCirc R k ⟨0, hk⟩)
  have hOutBool : ∀ v, C_out.eval (algInterpretation R) v 0 = 0 ∨
      C_out.eval (algInterpretation R) v 0 = 1 := fun v => by
    rw [eval_signCirc, eval_inputCirc, signFromOrder_eq_orderSign]
    exact orderSign_eq_zero_or_one _
  have hOut0 : ∀ v, Inv v → dec v = 0 → C_out.eval (algInterpretation R) v 0 = 0 := by
    intro v _ h0
    have hv0 : v ⟨0, hk⟩ = 0 := congrArg (fun z : NegCyclicRing R k => z.coeff ⟨0, hk⟩) h0
    rw [eval_signCirc, eval_inputCirc, hv0, signFromOrder_eq_orderSign, orderSign_zero]
  have hOut1 : ∀ v, Inv v → dec v = 1 → C_out.eval (algInterpretation R) v 0 = 1 := by
    intro v _ h1
    have hv1 : v ⟨0, hk⟩ = 1 := by
      have := congrArg (fun z : NegCyclicRing R k => z.coeff ⟨0, hk⟩) h1
      simpa using this
    rw [eval_signCirc, eval_inputCirc, hv1, signFromOrder_eq_orderSign, orderSign_of_pos h01]
  have hOutFan : C_out.FanInAtMost 2 :=
    fanIn_signCirc (inputCirc R k ⟨0, hk⟩) (fanIn_inputCirc _ _ _ _) le_rfl
  -- Helper: equality indicator `(1 - (a < b)) * (1 - (b < a))` on linearly ordered `R`.
  let eqCirc : ∀ {W : ℕ}, AlgebraicCircuit R W 1 → AlgebraicCircuit R W 1 →
      AlgebraicCircuit R W 1 := fun C₁ C₂ =>
    mulCirc (notCirc (ltCirc C₁ C₂)) (notCirc (ltCirc C₂ C₁))
  have hEqEval : ∀ {W : ℕ} (C₁ C₂ : AlgebraicCircuit R W 1) (u : Fin W → R),
      (eqCirc C₁ C₂).eval (algInterpretation R) u 0 =
        if C₁.eval (algInterpretation R) u 0 = C₂.eval (algInterpretation R) u 0 then 1 else 0 := by
    intro W C₁ C₂ u
    simp only [eqCirc, eval_mulCirc, eval_notCirc, eval_ltCirc]
    rcases lt_trichotomy (C₁.eval (algInterpretation R) u 0)
        (C₂.eval (algInterpretation R) u 0) with hlt | heq | hgt
    · have hne : C₁.eval (algInterpretation R) u 0 ≠ C₂.eval (algInterpretation R) u 0 :=
        ne_of_lt hlt
      have hng : ¬ (C₂.eval (algInterpretation R) u 0 < C₁.eval (algInterpretation R) u 0) :=
        not_lt_of_gt hlt
      simp [hlt, hng, hne]
    · simp [heq]
    · have hne : C₁.eval (algInterpretation R) u 0 ≠ C₂.eval (algInterpretation R) u 0 :=
        ne_of_gt hgt
      have hnl : ¬ (C₁.eval (algInterpretation R) u 0 < C₂.eval (algInterpretation R) u 0) :=
        not_lt_of_gt hgt
      simp [hnl, hgt, hne]
  let w2 (a : Fin 2) (s : Fin k) : AlgebraicCircuit R (2 * k) 1 :=
    inputCirc R (2 * k) (finProdFinEquiv (a, s))
  -- Lexicographic `<` circuit on `2 * k` wires.
  let lexLtCirc : AlgebraicCircuit R (2 * k) 1 :=
    foldAddCirc (List.ofFn fun r : Fin k =>
      mulCirc (ltCirc (w2 0 r) (w2 1 r))
        (foldMulCirc ((Finset.univ.filter fun t : Fin k => t < r).toList.map fun t =>
          eqCirc (w2 0 t) (w2 1 t))))
  have hLexEval : ∀ (u : Fin (2 * k) → R),
      lexLtCirc.eval (algInterpretation R) u 0 =
        @ite R (dec (fun r => u (finProdFinEquiv (0, r))) <
          dec (fun r => u (finProdFinEquiv (1, r)))) (Classical.propDecidable _) 1 0 := by
    intro u
    simp only [lexLtCirc, eval_foldAddCirc, List.map_ofFn, List.sum_ofFn, Function.comp_def,
      eval_mulCirc, eval_ltCirc, eval_foldMulCirc_finset, w2, eval_inputCirc]
    have hterm : ∀ r : Fin k,
        ((if u (finProdFinEquiv (0, r)) < u (finProdFinEquiv (1, r)) then (1 : R) else 0) *
          ∏ t ∈ Finset.univ.filter (fun t : Fin k => t < r),
            (eqCirc (inputCirc R (2 * k) (finProdFinEquiv (0, t)))
              (inputCirc R (2 * k) (finProdFinEquiv (1, t)))).eval
                (algInterpretation R) u 0) =
        @ite R ((∀ t : Fin k, t < r →
            u (finProdFinEquiv (0, t)) = u (finProdFinEquiv (1, t))) ∧
          u (finProdFinEquiv (0, r)) < u (finProdFinEquiv (1, r)))
          (Classical.propDecidable _) 1 0 := by
      intro r
      have hprod : (∏ t ∈ Finset.univ.filter (fun t : Fin k => t < r),
            (eqCirc (inputCirc R (2 * k) (finProdFinEquiv (0, t)))
              (inputCirc R (2 * k) (finProdFinEquiv (1, t)))).eval
                (algInterpretation R) u 0) =
          @ite R (∀ t : Fin k, t < r →
            u (finProdFinEquiv (0, t)) = u (finProdFinEquiv (1, t)))
            (Classical.propDecidable _) 1 0 := by
        simp_rw [hEqEval, eval_inputCirc]
        split_ifs with hall
        · exact Finset.prod_eq_one fun t ht => by
            have htEq := hall t (Finset.mem_filter.mp ht).2
            simp [htEq]
        · push Not at hall
          obtain ⟨t₀, ht₀, hne⟩ := hall
          exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ t₀, ht₀⟩)
            (by simp [hne])
      rw [hprod]
      split_ifs <;> first | exact mul_one 1 | exact mul_zero 1 | exact zero_mul _ | tauto
    simp_rw [hterm]
    by_cases hlt : dec (fun r => u (finProdFinEquiv (0, r))) <
        dec (fun r => u (finProdFinEquiv (1, r)))
    · simp only [hlt, ↓reduceIte]
      rw [NegCyclicRing.lt_iff_lex] at hlt
      obtain ⟨r₀, hpre, hr₀⟩ := hlt
      dsimp only [dec] at hpre hr₀
      rw [Finset.sum_eq_single r₀]
      · split_ifs with h
        · rfl
        · exact absurd ⟨hpre, hr₀⟩ h
      · intro r _ hne
        have hnot : ¬ ((∀ t : Fin k, t < r →
            u (finProdFinEquiv (0, t)) = u (finProdFinEquiv (1, t))) ∧
          u (finProdFinEquiv (0, r)) < u (finProdFinEquiv (1, r))) := by
          rintro ⟨hpre', hr'⟩
          rcases lt_or_gt_of_ne hne with hrr₀ | hr₀r
          · exact ne_of_lt hr' (hpre r hrr₀)
          · exact ne_of_lt hr₀ (hpre' r₀ hr₀r)
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ r₀) h
    · simp only [hlt, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hnot : ¬ ((∀ t : Fin k, t < r →
          u (finProdFinEquiv (0, t)) = u (finProdFinEquiv (1, t))) ∧
        u (finProdFinEquiv (0, r)) < u (finProdFinEquiv (1, r))) := by
        rintro ⟨hpre', hr'⟩
        exact hlt ((NegCyclicRing.lt_iff_lex _ _).mpr ⟨r, hpre', hr'⟩)
      simp [hnot]
  let mul2Coord (ℓ : Fin k) : AlgebraicCircuit R (2 * k) 1 :=
    foldAddCirc ((Finset.univ.filter fun uv : Fin k × Fin k =>
      (uv.1.1 + uv.2.1) % k = ℓ.1).toList.map fun uv =>
        mulCirc (constCirc (2 * k) (if uv.1.1 + uv.2.1 < k then (1 : R) else -1))
          (mulCirc (w2 0 uv.1) (w2 1 uv.2)))
  let gadget : (op : AlgOp (NegCyclicRing R k)) → AlgebraicCircuit R (op.arity * k) k
    | .const c => Circuit.pi fun s => constCirc (0 * k) (c.coeff s)
    | .add 0 => Circuit.pi fun s => inputCirc R (1 * k) (finProdFinEquiv (0, s))
    | .add 1 => Circuit.pi fun s => addCirc (w2 0 s) (w2 1 s)
    | .add (_ + 2) => Circuit.pi fun _ => constCirc _ 0
    | .mul 0 => Circuit.pi fun s => inputCirc R (1 * k) (finProdFinEquiv (0, s))
    | .mul 1 => Circuit.pi mul2Coord
    | .mul (_ + 2) => Circuit.pi fun _ => constCirc _ 0
    | .lt => Circuit.pi fun s => if s.1 = 0 then lexLtCirc else constCirc (2 * k) 0
  let D_gate : ℕ := k * k + 2 * k + 12
  let S_gate : ℕ := k * (k * k * 6 + k * (15 * k + 20) + 10)
  refine simSub_NC_of_gate_compiler hk enc Inv dec (fun _ => trivial) (fun _ => rfl)
    C_out hOutBool hOut0 hOut1 hOutFan gadget D_gate S_gate
    (fun op hop => ?_) (fun op hop => ?_) (fun op hop => ?_) (fun op hop u _ => ?_) i
  · cases op with
    | const c =>
      refine Circuit.depth_pi_le _ fun s => ?_
      rw [depth_constCirc]; dsimp only [D_gate]; omega
    | add r =>
      match r with
      | 0 =>
        refine Circuit.depth_pi_le _ fun s => ?_
        rw [depth_inputCirc]; omega
      | 1 =>
        refine Circuit.depth_pi_le _ fun s => ?_
        refine (depth_addCirc_le _ _ (by rw [depth_inputCirc]) (by rw [depth_inputCirc])).trans ?_
        dsimp only [D_gate]; omega
      | r + 2 => change r + 2 + 1 ≤ 2 at hop; omega
    | mul r =>
      match r with
      | 0 =>
        refine Circuit.depth_pi_le _ fun s => ?_
        rw [depth_inputCirc]; omega
      | 1 =>
        refine Circuit.depth_pi_le _ fun ℓ => ?_
        dsimp only [mul2Coord]
        have hlen : ((Finset.univ.filter fun uv : Fin k × Fin k =>
            (uv.1.1 + uv.2.1) % k = ℓ.1).toList.map fun uv =>
              mulCirc (constCirc (2 * k) (if uv.1.1 + uv.2.1 < k then (1 : R) else -1))
                (mulCirc (w2 0 uv.1) (w2 1 uv.2))).length ≤ k * k := by
          simp only [List.length_map, Finset.length_toList]
          exact (Finset.card_filter_le _ _).trans (by simp)
        have hd := depth_foldAddCirc_le (D := 2)
          ((Finset.univ.filter fun uv : Fin k × Fin k =>
            (uv.1.1 + uv.2.1) % k = ℓ.1).toList.map fun uv =>
              mulCirc (constCirc (2 * k) (if uv.1.1 + uv.2.1 < k then (1 : R) else -1))
                (mulCirc (w2 0 uv.1) (w2 1 uv.2)))
          (fun c hc => by
            obtain ⟨uv, _, rfl⟩ := List.mem_map.mp hc
            refine depth_mulCirc_le (D := 1) _ _ (le_of_eq (depth_constCirc _ _)) ?_
            exact depth_mulCirc_le (D := 0) _ _ (by simp [w2, depth_inputCirc])
              (by simp [w2, depth_inputCirc]))
        exact hd.trans (by dsimp only [D_gate]; omega)
      | r + 2 => change r + 2 + 1 ≤ 2 at hop; omega
    | lt =>
      refine Circuit.depth_pi_le _ fun s => ?_
      split_ifs
      · have hd := depth_foldAddCirc_le (D := k + 7)
          (List.ofFn fun r : Fin k =>
            mulCirc (ltCirc (w2 0 r) (w2 1 r))
              (foldMulCirc ((Finset.univ.filter fun t : Fin k => t < r).toList.map fun t =>
                eqCirc (w2 0 t) (w2 1 t))))
          (fun c hc => by
            obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hc
            refine depth_mulCirc_le _ _
              ((depth_ltCirc_le _ _ (by rw [depth_inputCirc]) (by rw [depth_inputCirc])).trans
                (by omega)) ?_
            have hfl : ((Finset.univ.filter fun t : Fin k => t < r).toList.map fun t =>
                eqCirc (w2 0 t) (w2 1 t)).length ≤ k := by
              simp only [List.length_map, Finset.length_toList]
              exact (Finset.card_filter_le _ _).trans (by simp)
            have hfm := depth_foldMulCirc_le (D := 5)
              ((Finset.univ.filter fun t : Fin k => t < r).toList.map fun t =>
                eqCirc (w2 0 t) (w2 1 t))
              (fun c' hc' => by
                obtain ⟨t, _, rfl⟩ := List.mem_map.mp hc'
                refine depth_mulCirc_le _ _
                  (depth_notCirc_le _ (depth_ltCirc_le _ _
                    (by rw [depth_inputCirc]) (by rw [depth_inputCirc])))
                  (depth_notCirc_le _ (depth_ltCirc_le _ _
                    (by rw [depth_inputCirc]) (by rw [depth_inputCirc]))))
            exact hfm.trans (by omega))
        exact hd.trans (by simp only [List.length_ofFn]; dsimp only [D_gate]; omega)
      · rw [depth_constCirc]; dsimp only [D_gate]; omega
  · cases op with
    | const c =>
      simp only [gadget, Circuit.size_pi, size_constCirc, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
      have : 1 ≤ k * k * 6 + k * (15 * k + 20) + 10 := by omega
      simpa using Nat.mul_le_mul_left k this
    | add r =>
      match r with
      | 0 => simp [gadget, Circuit.size_pi, size_inputCirc]
      | 1 =>
        simp only [gadget, Circuit.size_pi, size_addCirc, w2, size_inputCirc, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        exact Nat.mul_le_mul_left k (by omega)
      | r + 2 => change r + 2 + 1 ≤ 2 at hop; omega
    | mul r =>
      match r with
      | 0 => simp [gadget, Circuit.size_pi, size_inputCirc]
      | 1 =>
        simp only [gadget, Circuit.size_pi]
        have hterm : ∀ ℓ : Fin k, (mul2Coord ℓ).size ≤ k * k * 4 + 1 := by
          intro ℓ
          have hlen : ((Finset.univ.filter fun uv : Fin k × Fin k =>
              (uv.1.1 + uv.2.1) % k = ℓ.1).toList.map fun uv =>
                mulCirc (constCirc (2 * k) (if uv.1.1 + uv.2.1 < k then (1 : R) else -1))
                  (mulCirc (w2 0 uv.1) (w2 1 uv.2))).length ≤ k * k := by
            simp only [List.length_map, Finset.length_toList]
            exact (Finset.card_filter_le _ _).trans (by simp)
          have hS := size_foldAddCirc_le (S := 3)
            ((Finset.univ.filter fun uv : Fin k × Fin k =>
              (uv.1.1 + uv.2.1) % k = ℓ.1).toList.map fun uv =>
                mulCirc (constCirc (2 * k) (if uv.1.1 + uv.2.1 < k then (1 : R) else -1))
                  (mulCirc (w2 0 uv.1) (w2 1 uv.2)))
            (fun c hc => by
              obtain ⟨uv, _, rfl⟩ := List.mem_map.mp hc
              simp only [w2, size_mulCirc, size_constCirc, size_inputCirc]
              omega)
          exact hS.trans (Nat.add_le_add_right (Nat.mul_le_mul_right 4 hlen) 1)
        calc (∑ ℓ : Fin k, (mul2Coord ℓ).size)
            ≤ ∑ _ : Fin k, (k * k * 4 + 1) := Finset.sum_le_sum fun ℓ _ => hterm ℓ
          _ = k * (k * k * 4 + 1) := by simp
          _ ≤ S_gate := Nat.mul_le_mul_left k (by omega)
      | r + 2 => change r + 2 + 1 ≤ 2 at hop; omega
    | lt =>
      simp only [gadget, Circuit.size_pi]
      have hlexSz : lexLtCirc.size ≤ k * (15 * k + 10) + 1 := by
        have hS := size_foldAddCirc_le (S := 15 * k + 9)
          (List.ofFn fun r : Fin k =>
            mulCirc (ltCirc (w2 0 r) (w2 1 r))
              (foldMulCirc ((Finset.univ.filter fun t : Fin k => t < r).toList.map fun t =>
                eqCirc (w2 0 t) (w2 1 t))))
          (fun c hc => by
            obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hc
            rw [size_mulCirc, size_ltCirc, size_inputCirc, size_inputCirc]
            have hfl : ((Finset.univ.filter fun t : Fin k => t < r).toList.map fun t =>
                eqCirc (w2 0 t) (w2 1 t)).length ≤ k := by
              simp only [List.length_map, Finset.length_toList]
              exact (Finset.card_filter_le _ _).trans (by simp)
            have hfm := size_foldMulCirc_le (S := 11)
              ((Finset.univ.filter fun t : Fin k => t < r).toList.map fun t =>
                eqCirc (w2 0 t) (w2 1 t))
              (fun c' hc' => by
                obtain ⟨t, _, rfl⟩ := List.mem_map.mp hc'
                simp [eqCirc, w2, size_mulCirc, size_notCirc, size_ltCirc, size_inputCirc])
            have hm := Nat.mul_le_mul_right 12 hfl
            omega)
        simpa using hS
      calc (∑ s : Fin k, (if s.1 = 0 then lexLtCirc else constCirc (2 * k) 0).size)
          ≤ ∑ _ : Fin k, (k * (15 * k + 10) + 1) := Finset.sum_le_sum fun s _ => by
            split_ifs
            · exact hlexSz
            · rw [size_constCirc]; omega
        _ = k * (k * (15 * k + 10) + 1) := by simp
        _ ≤ S_gate := by
            refine Nat.mul_le_mul_left k ?_
            have : k * (15 * k + 10) ≤ k * (15 * k + 20) := Nat.mul_le_mul_left k (by omega)
            omega
  · cases op with
    | const c => exact Circuit.fanInAtMost_pi fun _ => fanIn_constCirc _ _ _
    | add r =>
      match r with
      | 0 => exact Circuit.fanInAtMost_pi fun _ => fanIn_inputCirc _ _ _ _
      | 1 =>
        exact Circuit.fanInAtMost_pi fun _ =>
          fanIn_addCirc _ _ (fanIn_inputCirc _ _ _ _) (fanIn_inputCirc _ _ _ _) le_rfl
      | r + 2 => change r + 2 + 1 ≤ 2 at hop; omega
    | mul r =>
      match r with
      | 0 => exact Circuit.fanInAtMost_pi fun _ => fanIn_inputCirc _ _ _ _
      | 1 =>
        refine Circuit.fanInAtMost_pi fun ℓ => fanIn_foldAddCirc _ fun c hc => ?_
        obtain ⟨uv, _, rfl⟩ := List.mem_map.mp hc
        exact fanIn_mulCirc _ _ (fanIn_constCirc _ _ _)
          (fanIn_mulCirc _ _ (fanIn_inputCirc _ _ _ _) (fanIn_inputCirc _ _ _ _) le_rfl) le_rfl
      | r + 2 => change r + 2 + 1 ≤ 2 at hop; omega
    | lt =>
      refine Circuit.fanInAtMost_pi fun s => ?_
      split_ifs
      · refine fanIn_foldAddCirc _ fun c hc => ?_
        obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hc
        refine fanIn_mulCirc _ _
          (fanIn_ltCirc _ _ (fanIn_inputCirc _ _ _ _) (fanIn_inputCirc _ _ _ _) le_rfl)
          (fanIn_foldMulCirc _ fun c' hc' => ?_) le_rfl
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hc'
        exact fanIn_mulCirc _ _
          (fanIn_notCirc _ (fanIn_ltCirc _ _ (fanIn_inputCirc _ _ _ _)
            (fanIn_inputCirc _ _ _ _) le_rfl) le_rfl)
          (fanIn_notCirc _ (fanIn_ltCirc _ _ (fanIn_inputCirc _ _ _ _)
            (fanIn_inputCirc _ _ _ _) le_rfl) le_rfl) le_rfl
      · exact fanIn_constCirc _ _ _
  · refine ⟨trivial, ?_⟩
    cases op with
    | const c =>
      ext s
      simp [dec, gadget, Circuit.eval_pi, eval_constCirc]
    | add r =>
      match r with
      | 0 =>
        ext s
        simp [dec, gadget, Circuit.eval_pi, eval_inputCirc, algInterpretation_add]
      | 1 =>
        ext s
        simp [dec, gadget, w2, Circuit.eval_pi, eval_addCirc, eval_inputCirc,
          algInterpretation_add, Fin.sum_univ_two]
      | r + 2 => change r + 2 + 1 ≤ 2 at hop; omega
    | mul r =>
      match r with
      | 0 =>
        ext s
        simp [dec, gadget, Circuit.eval_pi, eval_inputCirc, algInterpretation_mul]
      | 1 =>
        ext ℓ
        simp only [dec, gadget, Circuit.eval_pi, mul2Coord, eval_foldAddCirc_finset,
          algInterpretation_mul]
        change (∑ uv ∈ Finset.univ.filter (fun uv : Fin k × Fin k => (uv.1.1 + uv.2.1) % k = ℓ.1),
            (mulCirc (constCirc (2 * k) (if uv.1.1 + uv.2.1 < k then (1 : R) else -1))
              (mulCirc (w2 0 uv.1) (w2 1 uv.2))).eval (algInterpretation R) u 0) =
          (∏ a : Fin 2, (⟨fun r => u (finProdFinEquiv (a, r))⟩ : NegCyclicRing R k)).coeff ℓ
        rw [Fin.prod_univ_two, NegCyclicRing.mul_coeff, Finset.sum_filter]
        simp_rw [w2, eval_mulCirc, eval_constCirc, eval_inputCirc]
        exact Fintype.sum_prod_type _
      | r + 2 => change r + 2 + 1 ≤ 2 at hop; omega
    | lt =>
      ext s
      simp only [dec, gadget, Circuit.eval_pi, algInterpretation_lt]
      by_cases hs : s.1 = 0
      · simp only [hs, ↓reduceIte, hLexEval u]
        dsimp only [dec]
        split_ifs
        · simp [hs]
        · simp
      · simp only [hs, ↓reduceIte, eval_constCirc]
        split_ifs
        · simp [hs]
        · simp

/-- General `NC^i` simulation equivalence `NC^i_R =_sim NC^i_{R[j_k]}` over any linearly ordered
commutative ring `R` with `0 < 1` (`k ≥ 1`, all `i : ℕ`). -/
theorem nc_simEq_negCyclic (R : Type u) [CommRing R] [LinearOrder R] [Nontrivial R]
    (h01 : (0 : R) < 1) {k : ℕ} (hk : 0 < k) (i : ℕ) :
    SimEq (NCRing R i) (NCRing (NegCyclicRing R k) i) := by
  have _ : NeZero k := ⟨Nat.ne_of_gt hk⟩
  exact simEq_iff.mpr
    ⟨simSub_NC_of_orderPreserving_ringHom (NegCyclicRing.zero_lt_one_lex hk h01)
        (NegCyclicRing.ofBase R hk) (NegCyclicRing.ofBase_injective hk)
        (fun a b => (NegCyclicRing.ofBase_lt_iff hk a b).symm) i,
      nc_simSub_negCyclic_base R h01 hk i⟩

/-- **Theorem 5.2(2)** (`\label{theorem:nc-sim}`, `arxiv_ringcircs.tex:1726`):
`NC^i_ℤ =_sim NC^i_{ℤ[j_k]}` for all `k ≥ 1` and `i : ℕ`. -/
theorem nc_simEq_int_negCyclic {k : ℕ} (hk : 0 < k) (i : ℕ) :
    SimEq (NCRing ℤ i) (NCRing (NegCyclicRing ℤ k) i) :=
  nc_simEq_negCyclic ℤ Int.zero_lt_one hk i

/-- **Theorem 5.2(3)** (`\label{theorem:nc-sim}`, `arxiv_ringcircs.tex:1727`):
`NC^i_ℝ =_sim NC^i_{ℝ[j_k]}` for all `k ≥ 1` and `i : ℕ`. -/
theorem nc_simEq_real_negCyclic {k : ℕ} (hk : 0 < k) (i : ℕ) :
    SimEq (NCRing ℝ i) (NCRing (NegCyclicRing ℝ k) i) :=
  nc_simEq_negCyclic ℝ Real.zero_lt_one hk i

end

end Papers.arxiv_2302_13764
