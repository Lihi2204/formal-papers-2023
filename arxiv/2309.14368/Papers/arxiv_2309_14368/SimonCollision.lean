module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinsong Xu, Wenjie Liu, Wenbin Yu, "Quantum
   forgery attacks on COPA,AES-COPA and marble authenticated encryption algorithms",
   arXiv:2309.14368, https://arxiv.org/abs/2309.14368, DOI:
   https://doi.org/10.1007/s11128-021-03036-w. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.QueryComplexity.Quantum.SimonSearch
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct
import CslibFrontier.Foundations.Data.BitString.Sign
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simon's Algorithm with Additional Collisions and Section 6 Efficiency Bounds

This module builds directly on `CslibFrontier.Computability.QueryComplexity.Quantum.Simon` and
`CslibFrontier.Computability.QueryComplexity.Quantum.SimonSearch` to formalize:

1. **Simon's algorithm with additional collisions** (`arXiv:2309.14368`, Sections 2.2 and 6):
   for *any* periodic Boolean function `f : Cslib.BitString n → Cslib.BitString n` with nonzero
   period `s` and off-period collision probability at most `p₀`, running `m` rounds of
   `Cslib.Quantum.simonAlg` recovers `s` (event `Cslib.Quantum.simonFound m s`) with probability
   at least `1 - (2^n - 2) * ((1 + p₀) / 2)^m`, yielding the `1 - 2^n * (0.6454)^(c * n)` bound
   cited in Section 6 and Table 3 whenever `p₀ ≤ 0.2908`.
2. **Exact-promise and `(n + 1)`-bit padded-codomain wrappers**: connecting `Bool × BitString n`
   oracles (Section 3.3, Cases 1 and 2) directly to `Cslib.Quantum.simonAlg` and recalling the
   exponential quantum–classical query separation `Cslib.Quantum.simon_search_separation`.
3. **Section 6 efficiency comparisons** (`arXiv:2309.14368`, Table 3): concrete bounds at
   `c = 4, n = 128` showing that `1 - 2^128 * (0.6454)^512 > 1 - 2^(-128)` strictly dominates
   all classical forgery success probabilities in Table 3 while reducing queries from `Ω(2^(n/2))`
   (or `2^(n/3)`, `2^63`, `2^65`) to `c * n = 512`.

## Main definitions

* `Papers.arxiv_2309_14368.collisionProb`: the collision rate `Pr_x[f(x) = f(x ⊕ t)]`.
* `Papers.arxiv_2309_14368.boolProdEquivBitString`: additive equivalence
  `Bool × Cslib.BitString n ≃+ Cslib.BitString (n + 1)`.
* `Papers.arxiv_2309_14368.embedBoolProd`: embedding `Bool × BitString n → BitString n` into
  `BitString (n + 1) → BitString (n + 1)`.

## Main results

* `Papers.arxiv_2309_14368.measureProb_simonAlg_orthogonal`: exact probability
  `((1 + collisionProb f t) / 2)^m` that all `m` measured rows are orthogonal to `t`.
* `Papers.arxiv_2309_14368.le_measureProb_simonFound_of_collisionBound`: generalized Simon
  recovery probability bound with additional collisions.
* `Papers.arxiv_2309_14368.le_measureProb_simonFound_shi_06454`: the `1 - 2^n * 0.6454^(c*n)`
  bound from Section 6 / Table 3.
* `Papers.arxiv_2309_14368.shi_bound_c4_n128_beats_classical`: quantitative comparison against
  Table 3 classical attacks at `c = 4, n = 128`.
-/

public section

namespace Papers.arxiv_2309_14368

open Finset Cslib Cslib.BitString Cslib.QueryComplexity Cslib.Quantum

/-! ### Collision Probability and Single-Round Fourier Analysis -/

/-- The collision probability $\Pr_x[f(x) = f(x \oplus t)]$ of a function
$f : \{0, 1\}^n \to \{0, 1\}^n$ at shift $t \in \{0, 1\}^n$. -/
noncomputable def collisionProb {n : ℕ} (f : BitString n → BitString n) (t : BitString n) : ℝ :=
  (#{x : BitString n | f x = f (x + t)} : ℝ) / 2 ^ n

/-- `collisionProb` is nonnegative. -/
theorem collisionProb_nonneg {n : ℕ} (f : BitString n → BitString n) (t : BitString n) :
    0 ≤ collisionProb f t := by
  unfold collisionProb
  positivity

/-- Conjugating a function by an additive equivalence `e : α ≃+ BitString n` preserves its
collision probability. -/
theorem collisionProb_conj {n : ℕ} {α : Type*} [Fintype α] [AddGroup α] [DecidableEq α]
    (e : α ≃+ BitString n) (f : α → α) (t : α) :
    collisionProb (fun x => e (f (e.symm x))) (e t) =
      (#{x : α | f x = f (x + t)} : ℝ) / 2 ^ n := by
  unfold collisionProb
  congr 2
  refine Finset.card_bij (fun x _ => e.symm x) ?_ ?_ ?_
  · intro x hx
    have hfx : e (f (e.symm x)) = e (f (e.symm (x + e t))) := (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [map_add, AddEquiv.symm_apply_apply] at hfx
    exact e.injective hfx
  · intro x₁ _ x₂ _ h
    exact e.symm.injective h
  · intro y hy
    refine ⟨e y, mem_filter.mpr ⟨mem_univ _, ?_⟩, AddEquiv.symm_apply_apply _ _⟩
    dsimp only
    rw [AddEquiv.symm_apply_apply, ← map_add, AddEquiv.symm_apply_apply]
    exact congrArg e (mem_filter.mp hy).2

/-- `collisionProb` is at most $1$. -/
theorem collisionProb_le_one {n : ℕ} (f : BitString n → BitString n) (t : BitString n) :
    collisionProb f t ≤ 1 := by
  unfold collisionProb
  rw [div_le_one (by positivity)]
  have hle : #{x : BitString n | f x = f (x + t)} ≤ Fintype.card (BitString n) :=
    card_le_univ _
  rw [Cslib.BitString.card] at hle
  exact_mod_cast hle

/-- If `s` is a period of `f`, then `collisionProb f s = 1`. -/
theorem collisionProb_eq_one_of_periodic {n : ℕ} {f : BitString n → BitString n} {s : BitString n}
    (hf : ∀ x, f (x + s) = f x) : collisionProb f s = 1 := by
  unfold collisionProb
  have hall : (univ.filter fun x : BitString n => f x = f (x + s)) = univ :=
    filter_true_of_mem fun x _ => (hf x).symm
  rw [hall, card_univ, Cslib.BitString.card]
  have hpos : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  push_cast
  exact div_self hpos

/-- Post-composing by an injective map does not change `collisionProb`. -/
theorem collisionProb_comp_injective {n : ℕ} {f : BitString n → BitString n}
    {g : BitString n → BitString n} (hg : Function.Injective g) (t : BitString n) :
    collisionProb (g ∘ f) t = collisionProb f t := by
  unfold collisionProb
  have hfilt : (univ.filter fun x : BitString n => (g ∘ f) x = (g ∘ f) (x + t)) =
      univ.filter fun x : BitString n => f x = f (x + t) := by
    ext x
    simp [hg.eq_iff]
  rw [hfilt]

/-- Under an exact Simon promise `SimonPromise f s`, every off-period shift `t ∉ {0, s}` has
`collisionProb f t = 0`. -/
theorem collisionProb_eq_zero_of_simonPromise {n : ℕ} {f : BitString n → BitString n}
    {s t : BitString n} (hP : SimonPromise f s) (ht0 : t ≠ 0) (hts : t ≠ s) :
    collisionProb f t = 0 := by
  unfold collisionProb
  have hemp : (univ.filter fun x : BitString n => f x = f (x + t)) = ∅ := by
    rw [filter_eq_empty_iff]
    intro x _ hfx
    rcases (hP x (x + t)).mp hfx with h | h
    · apply ht0
      have h1 := congrArg (x + ·) h
      simpa [BitString.add_cancel_left] using h1
    · apply hts
      have h1 := congrArg (x + ·) h
      simpa [BitString.add_cancel_left] using h1
  rw [hemp, card_empty, Nat.cast_zero, zero_div]

private lemma signVal_add (a b : Bool) : signVal (a + b) = signVal a * signVal b := by
  cases a <;> cases b <;> dsimp only [HAdd.hAdd, Add.add] <;> norm_num [signVal]

private lemma signVal_zero : signVal (0 : Bool) = 1 := by
  rw [Bool.zero_eq_false, signVal_false]

private lemma signVal_sum {ι : Type*} (s : Finset ι) (g : ι → Bool) :
    signVal (∑ i ∈ s, g i) = ∏ i ∈ s, signVal (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [signVal_zero]
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha, signVal_add, ih]

private lemma sum_signVal_dotProduct {n : ℕ} (u : BitString n) :
    ∑ z : BitString n, signVal (u ⬝ᵥ z) = if u = 0 then (2 : ℝ) ^ n else 0 := by
  split_ifs with hu
  · subst hu
    simp [signVal_zero]
  · have hsum_split :
        ∑ z : BitString n, signVal (u ⬝ᵥ z) =
          (∑ z with z ⬝ᵥ u = false, (1 : ℝ)) + ∑ z with z ⬝ᵥ u = true, (-1 : ℝ) := by
      have hpart := (Finset.sum_filter_add_sum_filter_not (s := (univ : Finset (BitString n)))
        (p := fun z => z ⬝ᵥ u = false) (f := fun z => signVal (u ⬝ᵥ z))).symm
      rw [hpart]
      congr 1
      · refine sum_congr rfl fun z hz => ?_
        have hdot : u ⬝ᵥ z = false := by
          rw [dotProduct_comm]
          exact (mem_filter.mp hz).2
        rw [hdot, signVal_false]
      · refine sum_congr ?_ fun z hz => ?_
        · ext z; simp [Bool.not_eq_false]
        · have hdot : u ⬝ᵥ z = true := by
            rw [dotProduct_comm]
            simpa [Bool.not_eq_false] using (mem_filter.mp hz).2
          rw [hdot, signVal_true]
    have hfalse : #{z : BitString n | z ⬝ᵥ u = false} = 2 ^ (n - 1) :=
      card_dotProduct_eq_false hu
    have htot : #{z : BitString n | z ⬝ᵥ u = false} +
        #{z : BitString n | z ⬝ᵥ u = true} = 2 ^ n := by
      have h1 := card_filter_add_card_filter_not (s := (univ : Finset (BitString n)))
        (p := fun z => z ⬝ᵥ u = false)
      have h2 : (univ.filter fun z : BitString n => ¬(z ⬝ᵥ u = false)) =
          univ.filter fun z : BitString n => z ⬝ᵥ u = true := by
        ext z; simp [Bool.not_eq_false]
      rw [h2, card_univ, Cslib.BitString.card] at h1
      exact h1
    have hn : 1 ≤ n := by
      rcases n with _ | n
      · exact absurd (Subsingleton.elim u 0) hu
      · omega
    have htrue : #{z : BitString n | z ⬝ᵥ u = true} = 2 ^ (n - 1) := by
      have hpow : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
        rw [← two_mul, ← pow_succ', Nat.sub_add_cancel hn]
      omega
    rw [hsum_split, sum_const, sum_const, hfalse, htrue]
    simp

private noncomputable def rowAmp {n : ℕ} (f : BitString n → BitString n)
    (z y : BitString n) : ℝ :=
  ∑ a with f a = y, signVal (a ⬝ᵥ z)

private noncomputable def singleRoundProb {n : ℕ} (f : BitString n → BitString n)
    (z : BitString n) : ℝ :=
  ((2 : ℝ) ^ (2 * n))⁻¹ * ∑ y : BitString n, (rowAmp f z y) ^ 2

private lemma sum_signVal_mul_singleRoundProb {n : ℕ} (f : BitString n → BitString n)
    (t : BitString n) :
    ∑ z : BitString n, signVal (z ⬝ᵥ t) * singleRoundProb f z = collisionProb f t := by
  classical
  have hinner :
      ∑ z : BitString n, signVal (z ⬝ᵥ t) * ∑ y : BitString n, (rowAmp f z y) ^ 2 =
        (2 : ℝ) ^ n * (#{a : BitString n | f a = f (a + t)} : ℝ) := by
    have hstep1 : ∀ z : BitString n,
        ∑ y : BitString n, (rowAmp f z y) ^ 2 =
          ∑ a : BitString n, ∑ b with f b = f a, signVal ((a + b) ⬝ᵥ z) := by
      intro z
      calc
        ∑ y : BitString n, (rowAmp f z y) ^ 2
            = ∑ y : BitString n,
                ∑ a with f a = y, ∑ b with f b = y, signVal (a ⬝ᵥ z) * signVal (b ⬝ᵥ z) := by
              refine sum_congr rfl fun y _ => ?_
              rw [rowAmp, sq, sum_mul_sum]
        _ = ∑ y : BitString n,
              ∑ a with f a = y, ∑ b with f b = f a, signVal ((a + b) ⬝ᵥ z) := by
              refine sum_congr rfl fun y _ => sum_congr rfl fun a ha => ?_
              have hfa : f a = y := (mem_filter.mp ha).2
              rw [hfa]
              refine sum_congr rfl fun b _ => ?_
              rw [add_dotProduct, signVal_add]
        _ = ∑ a : BitString n, ∑ b with f b = f a, signVal ((a + b) ⬝ᵥ z) := by
              exact sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _
    simp_rw [hstep1, mul_sum]
    rw [sum_comm]
    have hswap : ∀ a : BitString n,
        ∑ z : BitString n, ∑ b with f b = f a, signVal (z ⬝ᵥ t) * signVal ((a + b) ⬝ᵥ z) =
          if f a = f (a + t) then (2 : ℝ) ^ n else 0 := by
      intro a
      rw [sum_comm]
      have hterm : ∀ b : BitString n,
          ∑ z : BitString n, signVal (z ⬝ᵥ t) * signVal ((a + b) ⬝ᵥ z) =
            if b = a + t then (2 : ℝ) ^ n else 0 := by
        intro b
        have hcomb : ∀ z : BitString n,
            signVal (z ⬝ᵥ t) * signVal ((a + b) ⬝ᵥ z) = signVal ((a + b + t) ⬝ᵥ z) := by
          intro z
          rw [dotProduct_comm z t, mul_comm, ← signVal_add, ← add_dotProduct]
        simp_rw [hcomb, sum_signVal_dotProduct]
        have hiff : a + b + t = 0 ↔ b = a + t := by
          constructor
          · intro h
            have h1 := congrArg (fun u => a + (u + t)) h
            simp only [zero_add] at h1
            have h2 : a + (a + b + t + t) = b := by
              rw [BitString.add_cancel_right, BitString.add_cancel_left]
            exact h2.symm.trans h1
          · rintro rfl
            rw [BitString.add_cancel_left, BitString.add_self]
        simp [hiff]
      simp_rw [hterm, sum_ite_eq', mem_filter, mem_univ, true_and]
      by_cases h : f a = f (a + t)
      · simp [h]
      · simp [Ne.symm h, h]
    simp_rw [hswap]
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]
  unfold singleRoundProb collisionProb
  have hpull :
      ∑ z : BitString n, signVal (z ⬝ᵥ t) * (((2 : ℝ) ^ (2 * n))⁻¹ *
          ∑ y : BitString n, (rowAmp f z y) ^ 2) =
        ((2 : ℝ) ^ (2 * n))⁻¹ *
          ∑ z : BitString n, signVal (z ⬝ᵥ t) * ∑ y : BitString n, (rowAmp f z y) ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun z _ => by ring
  rw [hpull, hinner, two_mul, pow_add]
  have hpos : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [hpos]

private lemma sum_singleRoundProb_orthogonal {n : ℕ} (f : BitString n → BitString n)
    (t : BitString n) :
    ∑ z with z ⬝ᵥ t = false, singleRoundProb f z = (1 + collisionProb f t) / 2 := by
  have htot : ∑ z : BitString n, singleRoundProb f z = 1 := by
    have h0 := sum_signVal_mul_singleRoundProb f 0
    have hc0 : collisionProb f 0 = 1 :=
      collisionProb_eq_one_of_periodic (s := 0) fun x => by simp
    simpa [hc0, signVal_zero] using h0
  have hind : ∀ z : BitString n,
      (if z ⬝ᵥ t = false then singleRoundProb f z else 0) =
        (singleRoundProb f z + signVal (z ⬝ᵥ t) * singleRoundProb f z) / 2 := by
    intro z
    cases h : z ⬝ᵥ t <;> simp [signVal]
  rw [sum_filter]
  simp_rw [hind, ← sum_div, sum_add_distrib, htot, sum_signVal_mul_singleRoundProb]

/-! ### Exact Factorization Across `m` Rounds of `Cslib.Quantum.simonAlg` -/

private lemma simonG_prod_amp {n m N : ℕ} (E : Fin N ≃ (Fin n → Bool) × Fin n)
    (f : BitString n → BitString n) (zs ys : Fin m × Fin n → Bool) :
    ∑ a with simonG E (simonInput E f) a = ys, signVal (a ⬝ᵥ zs) =
      ∏ r : Fin m, rowAmp f (Function.curry zs r) (Function.curry ys r) := by
  classical
  let e := Equiv.curry (Fin m) (Fin n) Bool
  have hG : ∀ a : Fin m × Fin n → Bool,
      simonG E (simonInput E f) a = ys ↔
        ∀ r : Fin m, f (e a r) = e ys r := by
    intro a
    constructor
    · intro h r
      funext j
      have := congrFun h (r, j)
      rw [simonG_apply, simonFun_simonInput] at this
      exact this
    · intro h
      funext ⟨r, j⟩
      rw [simonG_apply, simonFun_simonInput]
      exact congrFun (h r) j
  have hdot : ∀ a : Fin m × Fin n → Bool,
      signVal (a ⬝ᵥ zs) = ∏ r : Fin m, signVal (e a r ⬝ᵥ e zs r) := by
    intro a
    have hd : a ⬝ᵥ zs = ∑ r : Fin m, e a r ⬝ᵥ e zs r := by
      simp only [dotProduct, Fintype.sum_prod_type, e, Equiv.curry_apply, Function.curry_apply]
    rw [hd, signVal_sum]
  have hpi :
      ∑ a : Fin m × Fin n → Bool,
          (if simonG E (simonInput E f) a = ys then signVal (a ⬝ᵥ zs) else 0) =
        ∑ A : Fin m → BitString n,
          ∏ r : Fin m, (if f (A r) = e ys r then signVal (A r ⬝ᵥ e zs r) else 0) := by
    refine Fintype.sum_equiv e _ _ fun a => ?_
    by_cases h : ∀ r : Fin m, f (e a r) = e ys r
    · have h' : simonG E (simonInput E f) a = ys := (hG a).mpr h
      rw [ite_eq_left h', hdot a]
      refine prod_congr rfl fun r _ => by rw [ite_eq_left (h r)]
    · have h' : ¬(simonG E (simonInput E f) a = ys) := fun hg => h ((hG a).mp hg)
      rw [ite_eq_right h']
      push Not at h
      obtain ⟨r₀, hr₀⟩ := h
      exact (prod_eq_zero (mem_univ r₀) (ite_eq_right hr₀)).symm
  rw [sum_filter, hpi]
  have hfp := (Fintype.prod_sum
    (fun (r : Fin m) (a : BitString n) =>
      if f a = e ys r then signVal (a ⬝ᵥ e zs r) else 0)).symm
  rw [hfp]
  refine prod_congr rfl fun r _ => ?_
  rw [rowAmp, sum_filter]
  rfl

private def localWorkEquiv {m n : ℕ} :
    SimonWork m n ≃ (Fin m × Fin n → Bool) × (Fin m × Fin n → Bool) where
  toFun w := (w.xs, w.ys)
  invFun p := ⟨p.1, p.2⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

private lemma simonAlg_marginal_xs {n m N : ℕ} (E : Fin N ≃ (Fin n → Bool) × Fin n) (i₀ : Fin N)
    (f : BitString n → BitString n) (zs : Fin m × Fin n → Bool) :
    ∑ ys : Fin m × Fin n → Bool,
        ‖(run (simonAlg m E i₀) (simonInit i₀) (simonInput E f) (m * n)).ofLp
          (i₀, false, ⟨zs, ys⟩)‖ ^ 2 =
      ∏ r : Fin m, singleRoundProb f (Function.curry zs r) := by
  classical
  have hpt : ∀ ys : Fin m × Fin n → Bool,
      ‖(run (simonAlg m E i₀) (simonInit i₀) (simonInput E f) (m * n)).ofLp
        (i₀, false, ⟨zs, ys⟩)‖ ^ 2 =
        ((2 : ℝ) ^ (2 * n))⁻¹ ^ m *
          ∏ r : Fin m, (rowAmp f (Function.curry zs r) (Function.curry ys r)) ^ 2 := by
    intro ys
    rw [run_simonAlg_apply]
    simp only [and_self, ↓reduceIte]
    set c : ℝ := (Real.sqrt (2 ^ Fintype.card (Fin m × Fin n)))⁻¹ with hc
    have hc0 : 0 ≤ c := by positivity
    have hsumC :
        (∑ a with simonG E (simonInput E f) a = ys, ((signVal (a ⬝ᵥ zs) : ℝ) : ℂ)) =
          ((∑ a with simonG E (simonInput E f) a = ys, signVal (a ⬝ᵥ zs) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hsumC, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hc0]
    have hc4 : c ^ 4 = ((2 : ℝ) ^ (2 * n))⁻¹ ^ m := by
      have hsq : c ^ 2 = ((2 : ℝ) ^ (m * n))⁻¹ := by
        rw [hc, inv_pow, Real.sq_sqrt (by positivity), Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin]
      calc c ^ 4 = (c ^ 2) ^ 2 := by ring
        _ = (((2 : ℝ) ^ (m * n))⁻¹) ^ 2 := by rw [hsq]
        _ = (((2 : ℝ) ^ (m * n)) ^ 2)⁻¹ := by rw [inv_pow]
        _ = ((2 : ℝ) ^ (m * n * 2))⁻¹ := by rw [← pow_mul]
        _ = ((2 : ℝ) ^ (2 * n * m))⁻¹ := by rw [show m * n * 2 = 2 * n * m by ring]
        _ = (((2 : ℝ) ^ (2 * n)) ^ m)⁻¹ := by rw [pow_mul]
        _ = ((2 : ℝ) ^ (2 * n))⁻¹ ^ m := by rw [inv_pow]
    calc
      (c * c * |∑ a with simonG E (simonInput E f) a = ys, signVal (a ⬝ᵥ zs)|) ^ 2
          = c ^ 4 * (∑ a with simonG E (simonInput E f) a = ys, signVal (a ⬝ᵥ zs)) ^ 2 := by
            rw [mul_pow, sq_abs]
            ring
      _ = ((2 : ℝ) ^ (2 * n))⁻¹ ^ m *
            (∏ r : Fin m, rowAmp f (Function.curry zs r) (Function.curry ys r)) ^ 2 := by
            rw [hc4, simonG_prod_amp]
      _ = ((2 : ℝ) ^ (2 * n))⁻¹ ^ m *
            ∏ r : Fin m, (rowAmp f (Function.curry zs r) (Function.curry ys r)) ^ 2 := by
            rw [Finset.prod_pow]
  simp_rw [hpt, ← mul_sum]
  let e := Equiv.curry (Fin m) (Fin n) Bool
  have hsum_prod :
      ∑ ys : Fin m × Fin n → Bool,
          ∏ r : Fin m, (rowAmp f (Function.curry zs r) (Function.curry ys r)) ^ 2 =
        ∏ r : Fin m, ∑ y : BitString n, (rowAmp f (Function.curry zs r) y) ^ 2 := by
    have h1 :
        ∑ ys : Fin m × Fin n → Bool,
            ∏ r : Fin m, (rowAmp f (Function.curry zs r) (Function.curry ys r)) ^ 2 =
          ∑ Y : Fin m → BitString n,
            ∏ r : Fin m, (rowAmp f (Function.curry zs r) (Y r)) ^ 2 :=
      Fintype.sum_equiv e _ _ fun _ => rfl
    rw [h1]
    exact (Fintype.prod_sum
      (fun (r : Fin m) (y : BitString n) => (rowAmp f (Function.curry zs r) y) ^ 2)).symm
  rw [hsum_prod]
  have hconst : ((2 : ℝ) ^ (2 * n))⁻¹ ^ m =
      ∏ _r : Fin m, ((2 : ℝ) ^ (2 * n))⁻¹ := by
    rw [Finset.prod_const, card_univ, Fintype.card_fin]
  rw [hconst, ← Finset.prod_mul_distrib]
  rfl

private lemma measureProb_simonAlg_xs_filter {n m N : ℕ} (E : Fin N ≃ (Fin n → Bool) × Fin n)
    (i₀ : Fin N) (f : BitString n → BitString n) (P : (Fin m × Fin n → Bool) → Prop)
    [DecidablePred P] :
    measureProb (run (simonAlg m E i₀) (simonInit i₀) (simonInput E f) (m * n))
        (univ.filter fun p => P p.2.2.xs) =
      ∑ zs with P zs, ∏ r : Fin m, singleRoundProb f (Function.curry zs r) := by
  classical
  rw [measureProb, sum_filter]
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single i₀]
  · rw [Fintype.sum_prod_type, Fintype.sum_eq_single false]
    · rw [Fintype.sum_equiv localWorkEquiv _
        (fun q => if P q.1 then
          ‖(run (simonAlg m E i₀) (simonInit i₀) (simonInput E f) (m * n)).ofLp
            (i₀, false, ⟨q.1, q.2⟩)‖ ^ 2 else 0) (fun ⟨_, _⟩ => rfl)]
      rw [Fintype.sum_prod_type, sum_filter]
      refine sum_congr rfl fun zs _ => ?_
      split_ifs
      · exact simonAlg_marginal_xs E i₀ f zs
      · simp
    · intro b hb
      refine sum_eq_zero fun w _ => ?_
      split_ifs
      · rw [run_simonAlg_apply, ite_eq_right (fun h => hb h.2)]
        simp
      · rfl
  · intro i hi
    refine sum_eq_zero fun ⟨b, w⟩ _ => ?_
    split_ifs
    · rw [run_simonAlg_apply, ite_eq_right (fun h => hi h.1)]
      simp
    · rfl

/-- **Exact orthogonality probability across `m` rounds of `Cslib.Quantum.simonAlg`**: for ANY
Boolean function `f : BitString n → BitString n` and ANY `t : BitString n`, the probability that
all `m` measured rows are orthogonal to `t` equals `((1 + collisionProb f t) / 2) ^ m`. -/
theorem measureProb_simonAlg_orthogonal {n m N : ℕ} (E : Fin N ≃ (Fin n → Bool) × Fin n)
    (i₀ : Fin N) (f : BitString n → BitString n) (t : BitString n) :
    measureProb (run (simonAlg m E i₀) (simonInit i₀) (simonInput E f) (m * n))
        (univ.filter fun p => ∀ r : Fin m, Function.curry p.2.2.xs r ⬝ᵥ t = false) =
      ((1 + collisionProb f t) / 2) ^ m := by
  classical
  rw [measureProb_simonAlg_xs_filter (P := fun zs => ∀ r : Fin m, Function.curry zs r ⬝ᵥ t = false)]
  let e := Equiv.curry (Fin m) (Fin n) Bool
  have hsum :
      ∑ zs with (∀ r : Fin m, Function.curry zs r ⬝ᵥ t = false),
          ∏ r : Fin m, singleRoundProb f (Function.curry zs r) =
        ∑ Z : Fin m → BitString n,
          ∏ r : Fin m, if Z r ⬝ᵥ t = false then singleRoundProb f (Z r) else 0 := by
    rw [sum_filter]
    refine Fintype.sum_equiv e _ _ fun zs => ?_
    by_cases h : ∀ r : Fin m, Function.curry zs r ⬝ᵥ t = false
    · rw [ite_eq_left h]
      refine prod_congr rfl fun r _ => ?_
      change singleRoundProb f (Function.curry zs r) =
        if Function.curry zs r ⬝ᵥ t = false then singleRoundProb f (Function.curry zs r) else 0
      rw [ite_eq_left (h r)]
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨r₀, hr₀⟩ := h
      have h0 : (if e zs r₀ ⬝ᵥ t = false then singleRoundProb f (e zs r₀) else 0) = 0 := by
        change (if Function.curry zs r₀ ⬝ᵥ t = false then
          singleRoundProb f (Function.curry zs r₀) else 0) = 0
        exact ite_eq_right hr₀
      exact (prod_eq_zero (mem_univ r₀) h0).symm
  rw [hsum]
  have hfp := (Fintype.prod_sum
    (fun (_r : Fin m) (z : BitString n) =>
      if z ⬝ᵥ t = false then singleRoundProb f z else 0)).symm
  rw [hfp]
  have hrow :
      ∑ z : BitString n, (if z ⬝ᵥ t = false then singleRoundProb f z else 0) =
        (1 + collisionProb f t) / 2 := by
    rw [← sum_filter, sum_singleRoundProb_orthogonal]
  rw [Finset.prod_const, card_univ, Fintype.card_fin, hrow]

/-! ### Generalized Simon's Algorithm with Additional Collisions -/

private lemma measureProb_union_le {α : Type*} [DecidableEq α]
    (ψ : EuclideanSpace ℂ α) (A B : Finset α) :
    measureProb ψ (A ∪ B) ≤ measureProb ψ A + measureProb ψ B := by
  simp only [measureProb]
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun x => ‖ψ.ofLp x‖ ^ 2)
  have hnn : 0 ≤ ∑ x ∈ A ∩ B, ‖ψ.ofLp x‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith

private lemma measureProb_biUnion_le {α β : Type*} [DecidableEq α]
    (ψ : EuclideanSpace ℂ α) (S : Finset β) (g : β → Finset α) :
    measureProb ψ (S.biUnion g) ≤ ∑ b ∈ S, measureProb ψ (g b) := by
  classical
  induction S using Finset.induction with
  | empty => simp [measureProb]
  | insert b S hb ih =>
    rw [biUnion_insert, sum_insert hb]
    exact (measureProb_union_le ψ (g b) (S.biUnion g)).trans (by linarith)

/-- **Simon's algorithm with additional collisions** (`arXiv:2309.14368`, Sections 2.2 and 6;
Kaplan et al. 2016 / Shi et al. 2019): if `f : BitString n → BitString n` has nonzero period `s`
(`∀ x, f (x + s) = f x`) and every off-period shift `t ∉ {0, s}` has collision probability at most
`p₀`, then `m` rounds of `Cslib.Quantum.simonAlg` recover `s` with probability at least
`1 - (2 ^ n - 2) * ((1 + p₀) / 2) ^ m`. -/
theorem le_measureProb_simonFound_of_collisionBound {n m N : ℕ}
    (E : Fin N ≃ (Fin n → Bool) × Fin n) (i₀ : Fin N)
    {f : BitString n → BitString n} {s : BitString n} {p₀ : ℝ}
    (hs : s ≠ 0) (hper : ∀ x, f (x + s) = f x)
    (hcoll : ∀ t : BitString n, t ≠ 0 → t ≠ s → collisionProb f t ≤ p₀) :
    1 - (2 ^ n - 2) * ((1 + p₀) / 2) ^ m ≤
      measureProb (run (simonAlg m E i₀) (simonInit i₀) (simonInput E f) (m * n))
        (simonFound m s) := by
  classical
  set ψ := run (simonAlg m E i₀) (simonInit i₀) (simonInput E f) (m * n) with hψ
  set GoodS : Finset (Fin N × Bool × SimonWork m n) :=
    univ.filter fun p => ∀ r : Fin m, Function.curry p.2.2.xs r ⬝ᵥ s = false with hGoodS
  have hGoodS_prob : measureProb ψ GoodS = 1 := by
    rw [hψ, hGoodS, measureProb_simonAlg_orthogonal, collisionProb_eq_one_of_periodic hper]
    norm_num
  have hBadS_prob : measureProb ψ GoodSᶜ = 0 := by
    have hc := measureProb_compl ψ GoodS
    rw [hψ, norm_run, norm_simonInit, one_pow, hGoodS_prob] at hc
    linarith
  set W : Finset (BitString n) := (univ.erase 0).erase s with hW
  let BadT (t : BitString n) : Finset (Fin N × Bool × SimonWork m n) :=
    univ.filter fun p => ∀ r : Fin m, Function.curry p.2.2.xs r ⬝ᵥ t = false
  have hcompl_sub : (simonFound m s)ᶜ ⊆ GoodSᶜ ∪ W.biUnion BadT := by
    intro ⟨i, b, w⟩ hmem
    rw [mem_compl, mem_simonFound] at hmem
    by_cases hgs : ∀ r : Fin m, Function.curry w.xs r ⬝ᵥ s = false
    · apply mem_union_right
      have hnd : ¬SimonDetermines w.xs s := fun hd => hmem (simonSolve_eq hd)
      rw [SimonDetermines] at hnd
      push Not at hnd
      obtain ⟨t, ht⟩ := hnd
      have hback : t = 0 ∨ t = s → ∀ r : Fin m, Function.curry w.xs r ⬝ᵥ t = false := by
        rintro (rfl | rfl)
        · intro r; simp [Bool.zero_eq_false]
        · exact hgs
      rcases ht with ⟨h1, ht0, hts⟩ | ⟨⟨r, hr⟩, h2⟩
      · exact mem_biUnion.mpr ⟨t, mem_erase.mpr ⟨hts, mem_erase.mpr ⟨ht0, mem_univ _⟩⟩,
          mem_filter.mpr ⟨mem_univ _, h1⟩⟩
      · exact absurd (hback h2 r) hr
    · apply mem_union_left
      rw [mem_compl, hGoodS, mem_filter]
      exact fun h => hgs h.2
  have hW_card : (#W : ℝ) = 2 ^ n - 2 := by
    have h2le : 2 ≤ 2 ^ n := by
      rcases n with _ | n
      · exact absurd (Subsingleton.elim s 0) hs
      · calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hW_nat : #W = 2 ^ n - 2 := by
      rw [hW, card_erase_of_mem (mem_erase.mpr ⟨hs, mem_univ _⟩), card_erase_of_mem (mem_univ _),
        card_univ, Cslib.BitString.card]
      omega
    rw [hW_nat, Nat.cast_sub h2le]
    norm_num
  have hfail_le : measureProb ψ (simonFound m s)ᶜ ≤ (2 ^ n - 2) * ((1 + p₀) / 2) ^ m := by
    calc
      measureProb ψ (simonFound m s)ᶜ
          ≤ measureProb ψ (GoodSᶜ ∪ W.biUnion BadT) := measureProb_mono ψ hcompl_sub
      _ ≤ measureProb ψ GoodSᶜ + measureProb ψ (W.biUnion BadT) := measureProb_union_le ψ _ _
      _ ≤ 0 + ∑ t ∈ W, measureProb ψ (BadT t) := by
            rw [hBadS_prob]
            exact add_le_add_right (measureProb_biUnion_le ψ W BadT) 0
      _ = ∑ t ∈ W, ((1 + collisionProb f t) / 2) ^ m := by
            rw [zero_add]
            refine sum_congr rfl fun t _ => measureProb_simonAlg_orthogonal E i₀ f t
      _ ≤ ∑ _t ∈ W, ((1 + p₀) / 2) ^ m := by
            refine sum_le_sum fun t ht => ?_
            have hts : t ≠ s := (mem_erase.mp ht).1
            have ht0 : t ≠ 0 := (mem_erase.mp (mem_erase.mp ht).2).1
            have hnn : 0 ≤ (1 + collisionProb f t) / 2 := by
              have := collisionProb_nonneg f t
              linarith
            exact pow_le_pow_left₀ hnn (by linarith [hcoll t ht0 hts]) m
      _ = (2 ^ n - 2) * ((1 + p₀) / 2) ^ m := by
            rw [sum_const, nsmul_eq_mul, hW_card]
  have hcompl := measureProb_compl ψ (simonFound m s)
  rw [hψ, norm_run, norm_simonInit, one_pow] at hcompl
  linarith

/-- Paper-form collision bound (`1 - 2 ^ n * ((1 + p₀) / 2) ^ m`), immediate from
`le_measureProb_simonFound_of_collisionBound`. -/
theorem le_measureProb_simonFound_paper_form {n m N : ℕ}
    (E : Fin N ≃ (Fin n → Bool) × Fin n) (i₀ : Fin N)
    {f : BitString n → BitString n} {s : BitString n} {p₀ : ℝ}
    (hs : s ≠ 0) (hp₀ : -1 ≤ p₀) (hper : ∀ x, f (x + s) = f x)
    (hcoll : ∀ t : BitString n, t ≠ 0 → t ≠ s → collisionProb f t ≤ p₀) :
    1 - 2 ^ n * ((1 + p₀) / 2) ^ m ≤
      measureProb (run (simonAlg m E i₀) (simonInit i₀) (simonInput E f) (m * n))
        (simonFound m s) := by
  have h := le_measureProb_simonFound_of_collisionBound (m := m) E i₀ hs hper hcoll
  have hnn : 0 ≤ ((1 + p₀) / 2) ^ m := pow_nonneg (by linarith) m
  linarith

/-- **Section 6 / Table 3 `0.6454` success-probability bound** (`arXiv:2309.14368`, line 647):
whenever off-period collisions satisfy `collisionProb f t ≤ 2908 / 10000`, `c * n` rounds of
`Cslib.Quantum.simonAlg` recover `s` with probability at least `1 - 2^n * (0.6454)^(c * n)`. -/
theorem le_measureProb_simonFound_shi_06454 {n c N : ℕ}
    (E : Fin N ≃ (Fin n → Bool) × Fin n) (i₀ : Fin N)
    {f : BitString n → BitString n} {s : BitString n}
    (hs : s ≠ 0) (hper : ∀ x, f (x + s) = f x)
    (hcoll : ∀ t : BitString n, t ≠ 0 → t ≠ s → collisionProb f t ≤ 2908 / 10000) :
    1 - 2 ^ n * (6454 / 10000 : ℝ) ^ (c * n) ≤
      measureProb (run (simonAlg (c * n) E i₀) (simonInit i₀) (simonInput E f) (c * n * n))
        (simonFound (c * n) s) := by
  have h := le_measureProb_simonFound_paper_form (m := c * n) E i₀ hs (by norm_num) hper hcoll
  have hval : (1 + (2908 / 10000 : ℝ)) / 2 = 6454 / 10000 := by norm_num
  simpa [hval] using h

/-- **Exact Simon-promise recovery and classical separation** (`arXiv:2309.14368`, Section 2.2):
direct interface to `Cslib.Quantum.le_measureProb_simonFound` and
`Cslib.Quantum.simon_search_separation` (`O(n)` quantum rounds vs `Ω(2^(n/2))` classical queries).
-/
theorem simon_exact_promise_and_separation {n N : ℕ}
    (E : Fin N ≃ (Fin n → Bool) × Fin n) (i₀ : Fin N) (hn : 1 ≤ n) :
    (∀ f s, SimonPromise f s →
      3 / 4 < measureProb (run (simonAlg (n + 2) E i₀) (simonInit i₀) (simonInput E f)
        ((n + 2) * n)) (simonFound (n + 2) s)) ∧
    ∀ (μ : RandomizedDecisionTree (Fin N) (Fin n → Bool)) (S : (Fin N → Bool) → Fin n → Bool),
      (∀ X s, SimonPromise (simonFun E X) s → s ≠ 0 → S X = s) →
      (∀ X s, SimonPromise (simonFun E X) s → s ≠ 0 → μ.errorProb S X ≤ 1 / 3) →
      2 ^ n ≤ (μ.depth + 2 * n) ^ 2 := by
  have hsep := Cslib.Quantum.simon_search_separation E i₀ hn
  refine ⟨fun f s hP => ?_, hsep.2⟩
  have hP' : SimonPromise (simonFun E (simonInput E f)) s := by
    rwa [simonFun_simonInput]
  exact hsep.1 (simonInput E f) s hP'

/-! ### `(n + 1)`-Bit Embedding for `Bool × BitString n → BitString n` Oracles (Section 3.3) -/

/-- Additive equivalence `Bool × BitString n ≃+ BitString (n + 1)` prepending a single control
bit `b` as coordinate `0` (`b || x` in `arXiv:2309.14368`, Section 3.3, Cases 1 and 2). -/
def boolProdEquivBitString (n : ℕ) : Bool × BitString n ≃+ BitString (n + 1) where
  toFun p := Fin.cons p.1 p.2
  invFun x := (x 0, Fin.tail x)
  left_inv := fun ⟨b, x⟩ => Prod.ext rfl (funext fun i => by simp [Fin.tail])
  right_inv x := by
    funext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j; rfl
  map_add' := fun ⟨b₁, x₁⟩ ⟨b₂, x₂⟩ => by
    funext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j; rfl

/-- Embed an oracle `f : Bool × BitString n → BitString n` into
`BitString (n + 1) → BitString (n + 1)` by padding one constant `false` output bit, preserving
exact equality of outputs. -/
def embedBoolProd {n : ℕ} (f : Bool × BitString n → BitString n) :
    BitString (n + 1) → BitString (n + 1) :=
  fun y => Fin.cons false (f ((boolProdEquivBitString n).symm y))

/-- Equality of outputs of `embedBoolProd f` is equivalent to equality of outputs of `f`. -/
theorem embedBoolProd_eq_iff {n : ℕ} (f : Bool × BitString n → BitString n)
    (y₁ y₂ : BitString (n + 1)) :
    embedBoolProd f y₁ = embedBoolProd f y₂ ↔
      f ((boolProdEquivBitString n).symm y₁) = f ((boolProdEquivBitString n).symm y₂) := by
  constructor
  · intro h
    funext j
    have := congrFun h j.succ
    simpa [embedBoolProd] using this
  · intro h
    funext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j; simpa [embedBoolProd] using congrFun h j

/-- If `f : Bool × BitString n → BitString n` satisfies Simon's promise with period `s`, then
`embedBoolProd f` satisfies `Cslib.QueryComplexity.SimonPromise` with period
`boolProdEquivBitString n s`. -/
theorem simonPromise_embedBoolProd {n : ℕ} {f : Bool × BitString n → BitString n}
    {s : Bool × BitString n}
    (hP : ∀ p q, f p = f q ↔ q = p ∨ q = p + s) :
    SimonPromise (embedBoolProd f) (boolProdEquivBitString n s) := by
  intro y₁ y₂
  rw [embedBoolProd_eq_iff, hP]
  let e := boolProdEquivBitString n
  have h1 : e.symm y₂ = e.symm y₁ ↔ y₂ = y₁ := e.symm.injective.eq_iff
  have h2 : e.symm y₂ = e.symm y₁ + s ↔ y₂ = y₁ + e s := by
    have hs : e.symm (y₁ + e s) = e.symm y₁ + s := by
      rw [map_add, e.symm_apply_apply]
    rw [← hs]
    exact e.symm.injective.eq_iff
  exact or_congr h1 h2

/-- Quantum recovery via `Cslib.Quantum.simonAlg` for any exact-promise
`Bool × BitString n → BitString n` oracle (Sections 3.3 Cases 1 and 2). -/
theorem le_measureProb_simonFound_boolProd {n m N : ℕ}
    (E : Fin N ≃ (Fin (n + 1) → Bool) × Fin (n + 1)) (i₀ : Fin N)
    {f : Bool × BitString n → BitString n} {s : Bool × BitString n}
    (hP : ∀ p q, f p = f q ↔ q = p ∨ q = p + s) :
    1 - (2 ^ (n + 1) - 1) / 2 ^ m ≤
      measureProb (run (simonAlg m E i₀) (simonInit i₀) (simonInput E (embedBoolProd f))
        (m * (n + 1))) (simonFound m (boolProdEquivBitString n s)) := by
  have hP' : SimonPromise (simonFun E (simonInput E (embedBoolProd f)))
      (boolProdEquivBitString n s) := by
    rw [simonFun_simonInput]
    exact simonPromise_embedBoolProd hP
  exact Cslib.Quantum.le_measureProb_simonFound E i₀ hP'

/-! ### Section 6 Efficiency Comparison (`arXiv:2309.14368`, Table 3) -/

/-- For every block length $n \ge 1$ at $c = 4$, the Section 6 success-probability lower bound
$1 - 2^n \cdot (0.6454)^{4n}$ strictly exceeds $1 - 2^{-n}$ (`arXiv:2309.14368`, line 647; in
particular at $n = 128$, it exceeds $1 - 2^{-128}$). -/
theorem shi_bound_c4_gt {n : ℕ} (hn : 1 ≤ n) :
    1 - (1 / 2 : ℝ) ^ n < 1 - (2 : ℝ) ^ n * (6454 / 10000 : ℝ) ^ (4 * n) := by
  have hbase : (2 : ℝ) * (6454 / 10000 : ℝ) ^ 4 < 1 / 2 := by norm_num
  have hpow : ((2 : ℝ) * (6454 / 10000 : ℝ) ^ 4) ^ n < (1 / 2 : ℝ) ^ n :=
    pow_lt_pow_left₀ hbase (by positivity) (by omega)
  have hrew : (2 : ℝ) ^ n * (6454 / 10000 : ℝ) ^ (4 * n) =
      ((2 : ℝ) * (6454 / 10000 : ℝ) ^ 4) ^ n := by
    rw [mul_pow, ← pow_mul]
  rw [hrew]
  exact sub_lt_sub_left hpow 1

/-- At `c = 4` and `n = 128`, the Section 6 quantum success probability bound strictly exceeds
all classical forgery probabilities listed in Table 3 (`arXiv:2309.14368`, Table 3):
$32\%$ (Lu/Fuhr on Marble), $25\%$ (Nandi on COPA), $6\%$ (Lu on AES-COPA), and
$1 - e^{-2^{\sigma + \varphi - 128}}$ for all integers $1 \le \sigma, \varphi < 64$ (Lu on COPA). -/
theorem shi_bound_c4_n128_beats_classical :
    (32 / 100 : ℝ) < 1 - (2 : ℝ) ^ 128 * (6454 / 10000 : ℝ) ^ (4 * 128) ∧
    (25 / 100 : ℝ) < 1 - (2 : ℝ) ^ 128 * (6454 / 10000 : ℝ) ^ (4 * 128) ∧
    (6 / 100 : ℝ) < 1 - (2 : ℝ) ^ 128 * (6454 / 10000 : ℝ) ^ (4 * 128) ∧
    ∀ σ φ : ℕ, 1 ≤ σ → σ < 64 → 1 ≤ φ → φ < 64 →
      1 - Real.exp (-(2 : ℝ) ^ ((σ + φ : ℤ) - 128)) <
        1 - (2 : ℝ) ^ 128 * (6454 / 10000 : ℝ) ^ (4 * 128) := by
  have hmain := shi_bound_c4_gt (n := 128) (by omega)
  have h128 : (1 / 2 : ℝ) ^ 128 < 1 / 2 := by
    have h2 : (1 / 2 : ℝ) ^ 128 ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h4 : (1 / 2 : ℝ) ^ 2 < 1 / 2 := by norm_num
    exact lt_of_le_of_lt h2 h4
  have hhalf : (1 / 2 : ℝ) < 1 - (1 / 2 : ℝ) ^ 128 := by
    have h := sub_lt_sub_left h128 1
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
    exact h
  have hgt_half : (1 / 2 : ℝ) < 1 - (2 : ℝ) ^ 128 * (6454 / 10000 : ℝ) ^ (4 * 128) :=
    lt_trans hhalf hmain
  refine ⟨lt_trans (by norm_num) hgt_half, lt_trans (by norm_num) hgt_half,
    lt_trans (by norm_num) hgt_half, fun σ φ _ hσ _ hφ => ?_⟩
  have hle : ((σ + φ : ℤ) - 128) ≤ -2 := by omega
  have hzpow : (2 : ℝ) ^ ((σ + φ : ℤ) - 128) ≤ (2 : ℝ) ^ (-2 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) hle
  have hquarter : (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 := by norm_num
  rw [hquarter] at hzpow
  have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-(2 : ℝ) ^ ((σ + φ : ℤ) - 128)) := by
    have h1 : -(1 / 4 : ℝ) ≤ -(2 : ℝ) ^ ((σ + φ : ℤ) - 128) := neg_le_neg hzpow
    have h2 : Real.exp (-(1 / 4 : ℝ)) ≤ Real.exp (-(2 : ℝ) ^ ((σ + φ : ℤ) - 128)) :=
      Real.exp_le_exp.mpr h1
    have h3 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
      have hadd := Real.add_one_le_exp (-(1 / 4 : ℝ))
      exact le_trans (by norm_num) hadd
    exact le_trans h3 h2
  have hle_half : 1 - Real.exp (-(2 : ℝ) ^ ((σ + φ : ℤ) - 128)) ≤ 1 / 2 := by
    have h := sub_le_sub_left hexp_ge 1
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
    exact h
  exact lt_of_le_of_lt hle_half hgt_half

/-- At `c = 4` and `n = 128`, the quantum query count `c * n = 512` is strictly smaller than
every classical query count in Table 3 (`2^42 < 2^(128/3)`, `2^63`, `2^65`). -/
theorem quantum_queries_lt_classical :
    4 * 128 < 2 ^ 42 ∧ 2 ^ 42 < 2 ^ 63 ∧ 2 ^ 63 < 2 ^ 65 := by
  norm_num

end Papers.arxiv_2309_14368
