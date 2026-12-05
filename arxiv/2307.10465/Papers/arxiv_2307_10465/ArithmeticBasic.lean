module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paola D'Aquino, Angus Macintyre,
   "Commutative unital rings elementarily equivalent to prescribed product rings",
   arXiv:2307.10465, https://arxiv.org/abs/2307.10465, DOI:
   https://doi.org/10.4064/fm232-8-2023. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Arithmetic.EndExtension
public import PaperLib.ModelTheory.Arithmetic.PeanoTheory
public import PaperLib.ModelTheory.Arithmetic.RobinsonSemiring
import PaperLib.ModelTheory.Arithmetic.ArithmetizedCoding

/-!
# Basic Arithmetic, Prime-Power Factorization, and $\Delta_0$-CRT in Models of $\mathsf{PA}$

This module develops the arithmetic infrastructure in an arbitrary compatible model
`M ⊨ peanoTheory` needed for the analysis of residue rings `M / nM` in
D'Aquino–Macintyre (`arXiv:2307.10465`, Section 3):

1. Order, cancellation, truncated subtraction `paSub`, Euclidean division `paDiv`/`paMod`,
   and strong definable induction `definable₁_strong_induction`.
2. Primes `IsPrimeM`, coprimality `IsCoprimeM`, existence of prime divisors, Bézout's identity,
   Euclid's lemma, and the two-modulus Chinese Remainder Theorem.
3. Prime powers `IsPrimePowerM`, maximal prime powers dividing `n` (`IsMaxPrimePowerDvd`,
   `maxPrimePowers`), uniqueness of the maximal power of each prime dividing `n`, pairwise
   coprimality, and divisibility/congruence reduction to `maxPrimePowers n`.
4. Definable products of pairwise coprime moduli `IsCoprimeProd`, definable PA-CRT
   (`pa_crt_definable`), Theorem 3.1 (`thm_delta0_crt`, $\Delta_0$-CRT), and specialized CRT
   on `maxPrimePowers n` (`crt_maxPrimePowers`).

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2307_10465

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula FirstOrder.Arithmetic

variable {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
  [M ⊨ FirstOrder.Arithmetic.peanoTheory]

/-! ### 1. Order, Cancellation, Truncated Subtraction, and Euclidean Division -/

section BasicOrderAndDivMod

/-- Every element of a compatible model of $\mathsf{PA}$ is nonnegative. -/
theorem pa_zero_le (x : M) : (0 : M) ≤ x := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  exact zero_le

/-- Every nonzero element of a compatible model of $\mathsf{PA}$ is strictly positive. -/
theorem pa_pos_of_ne_zero {x : M} (hx : x ≠ 0) : (0 : M) < x :=
  lt_of_le_of_ne (pa_zero_le x) hx.symm

/-- Every strictly positive element of a compatible model of $\mathsf{PA}$ is at least `1`. -/
theorem pa_one_le_of_pos {x : M} (hx : 0 < x) : (1 : M) ≤ x := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  simpa only [zero_add] using Order.add_one_le_iff.mpr hx

/-- If `a ≤ b` in a model of $\mathsf{PA}$, then `b = a + c` for some `c : M`. -/
theorem pa_exists_add_of_le {a b : M} (h : a ≤ b) : ∃ c : M, a + c = b := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨c, hc⟩ := exists_add_of_le h
  exact ⟨c, hc.symm⟩

/-- Discreteness of the order in a model of $\mathsf{PA}$: `a < b ↔ a + 1 ≤ b`. -/
theorem pa_lt_iff_add_one_le {a b : M} : a < b ↔ a + 1 ≤ b := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  exact Order.add_one_le_iff.symm

/-- Right additive cancellation in a model of $\mathsf{PA}$. -/
theorem pa_add_right_cancel {a b c : M} (h : a + c = b + c) : a = b := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  exact add_right_cancel h

/-- Left additive cancellation in a model of $\mathsf{PA}$. -/
theorem pa_add_left_cancel {a b c : M} (h : c + a = c + b) : a = b :=
  pa_add_right_cancel (by simpa only [add_comm] using h)

/-- Right multiplicative cancellation by a nonzero element in a model of $\mathsf{PA}$. -/
theorem pa_mul_right_cancel {a b c : M} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have hcpos : (0 : M) < c := pa_pos_of_ne_zero hc
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact absurd h (mul_lt_mul_of_pos_right hlt hcpos).ne
  · rfl
  · exact absurd h.symm (mul_lt_mul_of_pos_right hgt hcpos).ne

/-- Left multiplicative cancellation by a nonzero element in a model of $\mathsf{PA}$. -/
theorem pa_mul_left_cancel {a b c : M} (hc : c ≠ 0) (h : c * a = c * b) : a = b :=
  pa_mul_right_cancel hc (by simpa only [mul_comm] using h)

/-- Only `1` divides `1` in a model of $\mathsf{PA}$. -/
theorem pa_eq_one_of_dvd_one {d : M} (hd : d ∣ 1) : d = 1 := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨k, hk⟩ := hd
  have hd1 : (1 : M) ≤ d := pa_one_le_of_pos (pa_pos_of_ne_zero fun h0 ↦ by simp [h0] at hk)
  have hk1 : (1 : M) ≤ k := pa_one_le_of_pos (pa_pos_of_ne_zero fun h0 ↦ by simp [h0] at hk)
  exact le_antisymm ((by simpa only [mul_one] using mul_le_mul_of_nonneg_left hk1 zero_le :
    d ≤ d * k).trans hk.symm.le) hd1

/-- If `d ∣ a` and `d ∣ a + b` in a model of $\mathsf{PA}$, then `d ∣ b`. -/
theorem pa_dvd_of_add_dvd {d a b : M} (h1 : d ∣ a) (h2 : d ∣ a + b) : d ∣ b := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨k₁, rfl⟩ := h1
  obtain ⟨k₂, hk₂⟩ := h2
  rcases eq_or_ne d 0 with rfl | hd_ne
  · simp only [zero_mul, zero_add] at hk₂
    exact ⟨0, by simp [hk₂]⟩
  · have hk_le : k₁ ≤ k₂ := by
      by_contra hlt
      exact not_lt_of_ge (hk₂ ▸ le_self_add : d * k₁ ≤ d * k₂)
        (mul_lt_mul_of_pos_left (lt_of_not_ge hlt) (pa_pos_of_ne_zero hd_ne))
    obtain ⟨k, hk⟩ := pa_exists_add_of_le hk_le
    exact ⟨k, pa_add_left_cancel (c := d * k₁) (by rw [hk₂, ← hk, mul_add])⟩

/-- Any divisor of a nonzero element in a model of $\mathsf{PA}$ is at most that element. -/
theorem pa_le_of_dvd {a b : M} (hb : b ≠ 0) (h : a ∣ b) : a ≤ b := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨k, rfl⟩ := h
  have hk1 : (1 : M) ≤ k := pa_one_le_of_pos (pa_pos_of_ne_zero fun h0 ↦ by simp [h0] at hb)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hk1 zero_le

/-- Divisibility is antisymmetric in a model of $\mathsf{PA}$. -/
theorem pa_dvd_antisymm {a b : M} (h1 : a ∣ b) (h2 : b ∣ a) : a = b := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact (zero_dvd_iff.mp h1).symm
  · rcases eq_or_ne b 0 with rfl | hb
    · exact zero_dvd_iff.mp h2
    · exact le_antisymm (pa_le_of_dvd hb h1) (pa_le_of_dvd ha h2)

/-- Truncated subtraction `a - b` in a model of $\mathsf{PA}$ (returning `0` when `a < b`). -/
noncomputable def paSub (a b : M) : M :=
  if h : b ≤ a then Classical.choose (pa_exists_add_of_le h) else 0

/-- Adding `b` on the left to `paSub a b` recovers `a` when `b ≤ a`. -/
theorem paSub_add_cancel {a b : M} (h : b ≤ a) : b + paSub a b = a := by
  rw [paSub, dite_eq_left h]
  exact Classical.choose_spec (pa_exists_add_of_le h)

/-- Adding `b` on the right to `paSub a b` recovers `a` when `b ≤ a`. -/
theorem add_paSub_cancel {a b : M} (h : b ≤ a) : paSub a b + b = a := by
  rw [add_comm, paSub_add_cancel h]

/-- Uniqueness characterization of `paSub`: if `a = b + c`, then `paSub a b = c`. -/
theorem paSub_eq_of_eq_add {a b c : M} (h : a = b + c) : paSub a b = c := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have hle : b ≤ a := h ▸ le_self_add
  exact pa_add_left_cancel (c := b) ((paSub_add_cancel hle).trans h)

/-- Truncated subtraction returns `0` when `a < b`. -/
theorem paSub_of_lt {a b : M} (h : a < b) : paSub a b = 0 := by
  rw [paSub, dite_eq_right (not_le_of_gt h)]

/-- Subtracting an element from itself yields `0`. -/
@[simp] theorem paSub_self (a : M) : paSub a a = 0 :=
  paSub_eq_of_eq_add (add_zero a).symm

/-- Subtracting `0` leaves an element unchanged. -/
@[simp] theorem paSub_zero (a : M) : paSub a 0 = a :=
  paSub_eq_of_eq_add (zero_add a).symm

/-- Truncated subtraction never exceeds the minuend. -/
theorem paSub_le (a b : M) : paSub a b ≤ a := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  by_cases h : b ≤ a
  · calc paSub a b ≤ b + paSub a b := le_add_self
      _ = a := paSub_add_cancel h
  · rw [paSub_of_lt (lt_of_not_ge h)]
    exact zero_le

/-- Truncated subtraction is strictly positive when `b < a`. -/
theorem paSub_pos_of_lt {a b : M} (h : b < a) : 0 < paSub a b :=
  pa_pos_of_ne_zero fun h0 ↦ h.ne ((add_zero b).symm.trans (h0 ▸ paSub_add_cancel h.le))

/-- Euclidean quotient of `a` by `b` in `M ⊨ peanoTheory` (defaulting to `0` when `b = 0`). -/
noncomputable def paDiv (a b : M) : M :=
  if h : b ≠ 0 then
    (Classical.choose (existsUnique_divMod_of_models_peanoTheory (a := a) (pa_pos_of_ne_zero h))).1
  else 0

/-- Euclidean remainder of `a` modulo `b` in `M ⊨ peanoTheory` (defaulting to `a` when `b = 0`). -/
noncomputable def paMod (a b : M) : M :=
  if h : b ≠ 0 then
    (Classical.choose (existsUnique_divMod_of_models_peanoTheory (a := a) (pa_pos_of_ne_zero h))).2
  else a

/-- Euclidean division identity: `b * paDiv a b + paMod a b = a` for `b ≠ 0`. -/
theorem paDiv_add_paMod (a : M) {b : M} (hb : b ≠ 0) : b * paDiv a b + paMod a b = a := by
  rw [paDiv, paMod, dite_eq_left hb, dite_eq_left hb]
  have hspec :=
    (Classical.choose_spec
      (existsUnique_divMod_of_models_peanoTheory (a := a) (pa_pos_of_ne_zero hb))).1
  rw [mul_comm]
  exact hspec.1.symm

/-- Remainder bound: `paMod a b < b` for `b ≠ 0`. -/
theorem paMod_lt (a : M) {b : M} (hb : b ≠ 0) : paMod a b < b := by
  rw [paMod, dite_eq_left hb]
  exact (Classical.choose_spec
    (existsUnique_divMod_of_models_peanoTheory (a := a) (pa_pos_of_ne_zero hb))).1.2

/-- Uniqueness of Euclidean quotient and remainder. -/
theorem paDiv_mod_unique {a b q r : M} (hdiv : a = b * q + r) (hr : r < b) :
    paDiv a b = q ∧ paMod a b = r := by
  have hb : b ≠ 0 := fun h0 ↦ not_lt_of_ge (pa_zero_le r) (h0 ▸ hr)
  rw [paDiv, paMod, dite_eq_left hb, dite_eq_left hb]
  have huniq :=
    (Classical.choose_spec
      (existsUnique_divMod_of_models_peanoTheory (a := a) (pa_pos_of_ne_zero hb))).2
  have heq := huniq (q, r) ⟨by rw [mul_comm]; exact hdiv, hr⟩
  exact ⟨(congrArg Prod.fst heq).symm, (congrArg Prod.snd heq).symm⟩

/-- Quotient by `0` is `0`. -/
@[simp] theorem paDiv_zero (a : M) : paDiv a 0 = 0 := by
  rw [paDiv, dite_eq_right (not_not.mpr rfl)]

/-- Remainder modulo `0` is the dividend itself. -/
@[simp] theorem paMod_zero (a : M) : paMod a 0 = a := by
  rw [paMod, dite_eq_right (not_not.mpr rfl)]

/-- Quotient of `0` by any element is `0`. -/
@[simp] theorem zero_paDiv (b : M) : paDiv 0 b = 0 := by
  rcases eq_or_ne b 0 with rfl | hb
  · exact paDiv_zero 0
  · exact (paDiv_mod_unique (q := 0) (r := 0) (by simp) (pa_pos_of_ne_zero hb)).1

/-- Remainder of `0` modulo any element is `0`. -/
@[simp] theorem zero_paMod (b : M) : paMod 0 b = 0 := by
  rcases eq_or_ne b 0 with rfl | hb
  · exact paMod_zero 0
  · exact (paDiv_mod_unique (q := 0) (r := 0) (by simp) (pa_pos_of_ne_zero hb)).2

/-- Any element strictly smaller than the modulus is its own remainder. -/
theorem paMod_eq_self_of_lt {a b : M} (h : a < b) : paMod a b = a :=
  (paDiv_mod_unique (q := 0) (r := a) (by simp) h).2

/-- Remainder of `b` modulo `b` is `0`. -/
@[simp] theorem paMod_self (b : M) : paMod b b = 0 := by
  rcases eq_or_ne b 0 with rfl | hb
  · exact paMod_zero 0
  · exact (paDiv_mod_unique (q := 1) (r := 0) (by simp) (pa_pos_of_ne_zero hb)).2

/-- Remainder is idempotent. -/
@[simp] theorem paMod_paMod (a b : M) : paMod (paMod a b) b = paMod a b := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · exact paMod_eq_self_of_lt (paMod_lt a hb)

/-- Adding a multiple of `b` does not change the remainder modulo `b`. -/
theorem paMod_add_mul (a b k : M) : paMod (a + b * k) b = paMod a b := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · exact (paDiv_mod_unique (q := paDiv a b + k) (r := paMod a b)
      (by rw [mul_add, add_right_comm, paDiv_add_paMod a hb]) (paMod_lt a hb)).2

/-- Adding a multiple of `b` on the left does not change the remainder modulo `b`. -/
theorem paMod_mul_add (a b k : M) : paMod (b * k + a) b = paMod a b := by
  rw [add_comm, paMod_add_mul]

/-- Reducing modulo a divisor `c ∣ b` absorbs an outer reduction modulo `b`. -/
theorem paMod_paMod_of_dvd (a : M) {b c : M} (h : c ∣ b) : paMod (paMod a b) c = paMod a c := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · obtain ⟨k, rfl⟩ := h
    calc paMod (paMod a (c * k)) c
        = paMod (c * (k * paDiv a (c * k)) + paMod a (c * k)) c := (paMod_mul_add _ _ _).symm
      _ = paMod a c := by rw [← mul_assoc, paDiv_add_paMod a hb]

/-- Addition compatibility of `paMod`. -/
theorem paMod_add_paMod (a b n : M) : paMod (paMod a n + paMod b n) n = paMod (a + b) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have ha := paDiv_add_paMod a hn
    have hb := paDiv_add_paMod b hn
    have hsum : a + b = n * (paDiv a n + paDiv b n) + (paMod a n + paMod b n) := by
      calc a + b = (n * paDiv a n + paMod a n) + (n * paDiv b n + paMod b n) := by rw [ha, hb]
        _ = n * (paDiv a n + paDiv b n) + (paMod a n + paMod b n) := by ring
    rw [hsum, paMod_mul_add]

/-- Multiplication compatibility of `paMod`. -/
theorem paMod_mul_paMod (a b n : M) : paMod (paMod a n * paMod b n) n = paMod (a * b) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have ha := paDiv_add_paMod a hn
    have hb := paDiv_add_paMod b hn
    have hprod : a * b = n * (n * paDiv a n * paDiv b n + paDiv a n * paMod b n +
        paMod a n * paDiv b n) + paMod a n * paMod b n := by
      calc a * b = (n * paDiv a n + paMod a n) * (n * paDiv b n + paMod b n) := by rw [ha, hb]
        _ = n * (n * paDiv a n * paDiv b n + paDiv a n * paMod b n +
            paMod a n * paDiv b n) + paMod a n * paMod b n := by ring
    rw [hprod, paMod_mul_add]

/-- Divisibility is equivalent to zero remainder modulo `b`. -/
theorem dvd_iff_paMod_eq_zero {a b : M} : b ∣ a ↔ paMod a b = 0 := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp [zero_dvd_iff]
  · constructor
    · rintro ⟨k, rfl⟩
      exact (paDiv_mod_unique (q := k) (r := 0) (by simp) (pa_pos_of_ne_zero hb)).2
    · intro h
      refine ⟨paDiv a b, ?_⟩
      have hdiv := paDiv_add_paMod a hb
      rw [h, add_zero] at hdiv
      exact hdiv.symm

/-- Exact quotient multiplication when `b ∣ a` and `b ≠ 0`. -/
theorem mul_paDiv_cancel {a b : M} (hb : b ≠ 0) (h : b ∣ a) : b * paDiv a b = a := by
  have hdiv := paDiv_add_paMod a hb
  rw [dvd_iff_paMod_eq_zero.mp h, add_zero] at hdiv
  exact hdiv

/-- For `a ≤ b`, equal remainders modulo `n` are equivalent to `n ∣ paSub b a`. -/
theorem paMod_eq_paMod_iff_dvd_diff {a b n : M} (h : a ≤ b) :
    paMod a n = paMod b n ↔ n ∣ paSub b a := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [paMod_zero, zero_dvd_iff]
    constructor
    · rintro rfl; exact paSub_self a
    · intro h0; have := paSub_add_cancel h; rw [h0, add_zero] at this; exact this
  · constructor
    · intro hmod
      have ha := paDiv_add_paMod a hn
      have hb := paDiv_add_paMod b hn
      have hq_le : paDiv a n ≤ paDiv b n := by
        obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
        by_contra hlt
        have hgt := lt_of_not_ge hlt
        have h1 : n * paDiv b n + paMod b n < n * paDiv a n + paMod a n := by
          rw [hmod]
          exact add_lt_add_left (mul_lt_mul_of_pos_left hgt (pa_pos_of_ne_zero hn)) _
        rw [ha, hb] at h1
        exact not_lt_of_ge h h1
      obtain ⟨k, hk⟩ := pa_exists_add_of_le hq_le
      refine ⟨k, pa_add_left_cancel (c := a) ?_⟩
      rw [paSub_add_cancel h, ← ha, ← hb, ← hk, hmod, mul_add]; ring
    · rintro ⟨k, hk⟩
      have hba : b = a + n * k := by rw [← paSub_add_cancel h, hk]
      rw [hba, paMod_add_mul]

/-- Strong $\mathsf{PA}$ induction for definable predicates. -/
theorem definable₁_strong_induction {A S : Set M} (hS : A.Definable₁ Language.arithmetic S)
    (hstep : ∀ x : M, (∀ y < x, y ∈ S) → x ∈ S) (x : M) : x ∈ S := by
  by_contra hx
  have hcompl : A.Definable₁ Language.arithmetic Sᶜ := by
    rw [Set.Definable₁] at hS ⊢
    exact hS.compl
  obtain ⟨m, hm, hmin⟩ := definable₁_exists_least hcompl ⟨x, hx⟩
  refine hm (hstep m fun y hy ↦ ?_)
  by_contra hy_not
  exact not_lt_of_ge (hmin y hy_not) hy

end BasicOrderAndDivMod

/-! ### 2. Formula Helpers, Primes, Coprimality, Bézout, and Euclid's Lemma -/

section FormulaHelpers

omit [M ⊨ FirstOrder.Arithmetic.peanoTheory] in
private lemma definable₁_of_boundedFormula {k : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty (k + 1)) (u : Fin k → M) :
    (Set.univ : Set M).Definable₁ Language.arithmetic
      {x : M | φ.Realize Empty.elim (Fin.snoc u x)} := by
  rw [Set.Definable₁, Set.definable_iff_exists_formula_sum]
  let g : Fin (k + 1) → Language.arithmetic.Term (((Set.univ : Set M) ⊕ Fin 1) ⊕ Fin 0) :=
    Fin.snoc (fun i ↦ Term.var (.inl (.inl ⟨u i, Set.mem_univ _⟩))) (Term.var (.inl (.inr 0)))
  let ψ : Language.arithmetic.BoundedFormula ((Set.univ : Set M) ⊕ Fin 1) (k + 1) :=
    (φ.relabel (n := 0) Empty.elim).castLE (Nat.zero_add (k + 1)).le
  refine ⟨ψ.substBound g, ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq, Formula.Realize, realize_substBound, ψ,
    BoundedFormula.realize_castLE_of_eq (Nat.zero_add (k + 1)), BoundedFormula.realize_relabel]
  refine iff_of_eq (congr_arg₂ (BoundedFormula.Realize φ) (Subsingleton.elim _ _) ?_)
  ext i
  simp only [Function.comp_apply]
  rw [show Fin.cast (Nat.zero_add (k + 1)) (Fin.natAdd 0 i) = i from Fin.ext (Nat.zero_add i.1)]
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [g]

private def dvdF {α : Type*} {n : ℕ} (t s : Language.arithmetic.Term (α ⊕ Fin n)) :
    Language.arithmetic.BoundedFormula α n :=
  ∃' ((s.relabel (Sum.map id Fin.castSucc)) ='
    ((t.relabel (Sum.map id Fin.castSucc)) * &(Fin.last n)))

omit [M ⊨ FirstOrder.Arithmetic.peanoTheory] in
private lemma realize_dvdF {α : Type*} {n : ℕ} (t s : Language.arithmetic.Term (α ⊕ Fin n))
    (v : α → M) (xs : Fin n → M) :
    (dvdF t s).Realize v xs ↔ t.realize (Sum.elim v xs) ∣ s.realize (Sum.elim v xs) := by
  simp only [dvdF, BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual,
    realize_mul, Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_last,
    Term.realize_relabel]
  have hrel : ∀ u : Language.arithmetic.Term (α ⊕ Fin n),
      ∀ y : M, u.realize (Sum.elim v (Fin.snoc xs y) ∘ Sum.map id Fin.castSucc) =
        u.realize (Sum.elim v xs) := fun u y ↦ by
    congr 1; ext (a | i) <;> simp
  simp only [hrel, Dvd.dvd]

private def isPrimeF {α : Type*} {n : ℕ} (t : Language.arithmetic.Term (α ⊕ Fin n)) :
    Language.arithmetic.BoundedFormula α n :=
  Term.lt (L := Language.arithmetic) 1 t ⊓
    ∀' (dvdF (&(Fin.last n)) (t.relabel (Sum.map id Fin.castSucc)) ⟹
      ((&(Fin.last n) =' 1) ⊔ (&(Fin.last n) =' (t.relabel (Sum.map id Fin.castSucc)))))

private def isPrimePowerF {α : Type*} {n : ℕ} (t : Language.arithmetic.Term (α ⊕ Fin n)) :
    Language.arithmetic.BoundedFormula α n :=
  Term.lt (L := Language.arithmetic) 1 t ⊓
    ∃' (isPrimeF (&(Fin.last n)) ⊓
      dvdF (&(Fin.last n)) (t.relabel (Sum.map id Fin.castSucc)) ⊓
      ∀' ((isPrimeF (&(Fin.last (n + 1))) ⊓
          dvdF (&(Fin.last (n + 1)))
            ((t.relabel (Sum.map id Fin.castSucc)).relabel (Sum.map id Fin.castSucc))) ⟹
        (&(Fin.last (n + 1)) =' &(Fin.castSucc (Fin.last n)))))

private def isMaxPrimePowerDvdF {α : Type*} {n : ℕ}
    (tq tn : Language.arithmetic.Term (α ⊕ Fin n)) : Language.arithmetic.BoundedFormula α n :=
  isPrimePowerF tq ⊓ dvdF tq tn ⊓
    ∀' ((isPrimeF (&(Fin.last n)) ⊓
        dvdF (&(Fin.last n)) (tq.relabel (Sum.map id Fin.castSucc))) ⟹
      ∼(dvdF (&(Fin.last n) * tq.relabel (Sum.map id Fin.castSucc))
        (tn.relabel (Sum.map id Fin.castSucc))))

end FormulaHelpers

section PrimesAndBezout

/-- An element `p : M` is prime if `1 < p` and its only divisors are `1` and `p`. -/
def IsPrimeM (p : M) : Prop :=
  1 < p ∧ ∀ d : M, d ∣ p → d = 1 ∨ d = p

omit [CompatibleArithmetic M] [M ⊨ FirstOrder.Arithmetic.peanoTheory] in
/-- Definitional equation for `IsPrimeM`. -/
theorem isPrimeM_def (p : M) : IsPrimeM p = (1 < p ∧ ∀ d : M, d ∣ p → d = 1 ∨ d = p) := by rfl

omit [CompatibleArithmetic M] [M ⊨ FirstOrder.Arithmetic.peanoTheory] in
/-- Characterization of `IsPrimeM`. -/
theorem isPrimeM_iff {p : M} : IsPrimeM p ↔ 1 < p ∧ ∀ d : M, d ∣ p → d = 1 ∨ d = p := Iff.rfl

/-- Two elements `a, b : M` are coprime if their only common divisor is `1`. -/
def IsCoprimeM (a b : M) : Prop :=
  ∀ d : M, d ∣ a → d ∣ b → d = 1

omit [LinearOrder M] [CompatibleArithmetic M] [M ⊨ FirstOrder.Arithmetic.peanoTheory] in
/-- Definitional equation for `IsCoprimeM`. -/
theorem isCoprimeM_def (a b : M) : IsCoprimeM a b = (∀ d : M, d ∣ a → d ∣ b → d = 1) := by rfl

omit [LinearOrder M] [CompatibleArithmetic M] [M ⊨ FirstOrder.Arithmetic.peanoTheory] in
/-- Characterization of `IsCoprimeM`. -/
theorem isCoprimeM_iff {a b : M} : IsCoprimeM a b ↔ ∀ d : M, d ∣ a → d ∣ b → d = 1 := Iff.rfl

omit [LinearOrder M] [CompatibleArithmetic M] [M ⊨ FirstOrder.Arithmetic.peanoTheory] in
/-- Coprimality is symmetric. -/
theorem isCoprimeM_symm {a b : M} (h : IsCoprimeM a b) : IsCoprimeM b a :=
  fun d hdb hda ↦ h d hda hdb

/-- `1` is coprime to every element on the left. -/
theorem isCoprimeM_one_left (a : M) : IsCoprimeM 1 a :=
  fun _ hd _ ↦ pa_eq_one_of_dvd_one hd

/-- `1` is coprime to every element on the right. -/
theorem isCoprimeM_one_right (a : M) : IsCoprimeM a 1 :=
  fun _ _ hd ↦ pa_eq_one_of_dvd_one hd

omit [CompatibleArithmetic M] [M ⊨ FirstOrder.Arithmetic.peanoTheory] in
/-- A prime not dividing `a` is coprime to `a`. -/
theorem isCoprimeM_of_isPrimeM_not_dvd {p a : M} (hp : IsPrimeM p) (hnd : ¬ p ∣ a) :
    IsCoprimeM p a := fun d hdp hda ↦
  (hp.2 d hdp).resolve_right fun h ↦ hnd (h ▸ hda)

omit [M ⊨ FirstOrder.Arithmetic.peanoTheory] in
private lemma realize_isPrimeF {α : Type*} {n : ℕ} (t : Language.arithmetic.Term (α ⊕ Fin n))
    (v : α → M) (xs : Fin n → M) :
    (isPrimeF t).Realize v xs ↔ IsPrimeM (t.realize (Sum.elim v xs)) := by
  have hrel : ∀ y : M, t.realize (Sum.elim v (Fin.snoc xs y) ∘ Sum.map id Fin.castSucc) =
      t.realize (Sum.elim v xs) := fun y ↦ by
    congr 1; ext (a | i) <;> simp
  simp only [isPrimeF, BoundedFormula.realize_inf, Term.realize_lt, realize_one,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_dvdF,
    BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, Function.comp_apply,
    Term.realize_var, Sum.elim_inr, Fin.snoc_last, Term.realize_relabel, hrel, isPrimeM_iff]

/-- Every element `n > 1` in a model of $\mathsf{PA}$ has a prime divisor. -/
theorem exists_prime_dvd {n : M} (hn : 1 < n) : ∃ p : M, IsPrimeM p ∧ p ∣ n := by
  let φ : Language.arithmetic.BoundedFormula Empty 2 :=
    Term.lt (L := Language.arithmetic) 1 (&1) ⊓ dvdF (&1) (&0)
  have hφ : ∀ d : M, φ.Realize Empty.elim (Fin.snoc ![n] d) ↔ 1 < d ∧ d ∣ n := fun d ↦ by
    simp [φ, realize_dvdF]
  have hdef : (Set.univ : Set M).Definable₁ Language.arithmetic {d : M | 1 < d ∧ d ∣ n} := by
    simpa only [hφ] using definable₁_of_boundedFormula φ ![n]
  obtain ⟨p, ⟨hp1, hpn⟩, hmin⟩ := definable₁_exists_least hdef ⟨n, hn, dvd_rfl⟩
  refine ⟨p, ⟨hp1, fun d hdp ↦ ?_⟩, hpn⟩
  have hpne : p ≠ 0 := by
    obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
    exact (zero_lt_one.trans hp1).ne'
  have hdne : d ≠ 0 := fun h0 ↦ hpne (zero_dvd_iff.mp (h0 ▸ hdp))
  rcases eq_or_ne d 1 with rfl | hd1
  · exact Or.inl rfl
  · have h1d : 1 < d := lt_of_le_of_ne (pa_one_le_of_pos (pa_pos_of_ne_zero hdne)) hd1.symm
    exact Or.inr (le_antisymm (pa_le_of_dvd hpne hdp) (hmin d ⟨h1d, dvd_trans hdp hpn⟩))

/-- Bézout's identity in a model of $\mathsf{PA}$: for positive coprime `a, b`, there exist `u, v`
with `u * a = v * b + 1`. -/
theorem exists_bezout_of_isCoprimeM {a b : M} (ha : 0 < a) (hb : 0 < b) (hcop : IsCoprimeM a b) :
    ∃ u v : M, u * a = v * b + 1 := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  let φ : Language.arithmetic.BoundedFormula Empty 3 :=
    Term.lt (L := Language.arithmetic) 0 (&2) ⊓
      ∃' ∃' (((&3 * &0) =' (&4 * &1 + &2)) ⊔ ((&4 * &1) =' (&3 * &0 + &2)))
  have hφ : ∀ z : M, φ.Realize Empty.elim (Fin.snoc ![a, b] z) ↔
      0 < z ∧ ∃ x y : M, x * a = y * b + z ∨ y * b = x * a + z := fun z ↦ by simp [φ]
  have hdef : (Set.univ : Set M).Definable₁ Language.arithmetic
      {z : M | 0 < z ∧ ∃ x y : M, x * a = y * b + z ∨ y * b = x * a + z} := by
    simpa only [hφ] using definable₁_of_boundedFormula φ ![a, b]
  obtain ⟨z, ⟨hz_pos, x, y, hxy⟩, hz_min⟩ :=
    definable₁_exists_least hdef ⟨a, ha, 1, 0, Or.inl (by simp)⟩
  have hz_dvd : ∀ {u v x' y' : M}, (x' * u = y' * v + z ∨ y' * v = x' * u + z) →
      (∀ r : M, 0 < r → (∃ x'' y'' : M, x'' * u = y'' * v + r ∨ y'' * v = x'' * u + r) → z ≤ r) →
      0 < u → z ∣ u := by
    intro u v x' y' hcomb hmin hu_pos
    have hzne : z ≠ 0 := hz_pos.ne'
    let q := paDiv u z
    let r := paMod u z
    have hdiv : z * q + r = u := paDiv_add_paMod u hzne
    have hr_lt : r < z := paMod_lt u hzne
    rcases eq_or_ne r 0 with hr0 | hr_ne
    · exact ⟨q, by rw [← hdiv, hr0, add_zero]⟩
    · exfalso
      refine not_lt_of_ge (hmin r (pa_pos_of_ne_zero hr_ne) ?_) hr_lt
      rcases hcomb with h1 | h2
      · have hq_ne : q ≠ 0 := fun hq0 ↦ by
          rw [hq0, mul_zero, zero_add] at hdiv
          exact not_lt_of_ge (hdiv ▸ hmin u hu_pos ⟨1, 0, Or.inl (by simp)⟩) hr_lt
        have hx_ne : x' ≠ 0 := fun hx0 ↦ by
          rw [hx0, zero_mul] at h1
          exact (add_pos_of_nonneg_of_pos zero_le hz_pos).ne' h1.symm
        obtain ⟨k, hk⟩ := pa_exists_add_of_le (pa_one_le_of_pos
          (mul_pos (pa_pos_of_ne_zero hq_ne) (pa_pos_of_ne_zero hx_ne)))
        refine ⟨k, q * y', Or.inr (pa_add_right_cancel (c := u) ?_)⟩
        calc (q * y') * v + u = q * (y' * v + z) + r := by rw [← hdiv]; ring
          _ = (1 + k) * u + r := by rw [← h1, ← mul_assoc, hk]
          _ = (k * u + r) + u := by ring
      · exact ⟨q * x' + 1, q * y', Or.inl <| by
          calc (q * x' + 1) * u = q * (x' * u + z) + r := by rw [← hdiv]; ring
            _ = (q * y') * v + r := by rw [← h2]; ring⟩
  have hz1 : z = 1 := hcop z
    (hz_dvd hxy (fun r hr hc ↦ hz_min r ⟨hr, hc⟩) ha)
    (hz_dvd hxy.symm (fun r hr ⟨u, v, hc⟩ ↦ hz_min r ⟨hr, v, u, hc.symm⟩) hb)
  subst hz1
  rcases hxy with h1 | h2
  · exact ⟨x, y, h1⟩
  · let m := x + y + 1
    obtain ⟨x', hx'⟩ := pa_exists_add_of_le ((le_self_add.trans le_self_add : x ≤ m).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (pa_one_le_of_pos hb) zero_le))
    obtain ⟨y', hy'⟩ := pa_exists_add_of_le ((le_add_self.trans le_self_add : y ≤ m).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (pa_one_le_of_pos ha) zero_le))
    refine ⟨x', y', pa_add_right_cancel (c := x * a) ?_⟩
    calc x' * a + x * a = (x + x') * a := by ring
      _ = (y + y') * b := by rw [hx', hy']; ring
      _ = (y' * b + 1) + x * a := by rw [add_mul, h2]; ring

/-- Multiplicative inverse modulo `b > 1` for any `a` coprime to `b`. -/
theorem exists_mul_paMod_eq_one_of_isCoprimeM {a b : M} (hb : 1 < b) (hcop : IsCoprimeM a b) :
    ∃ u : M, u < b ∧ paMod (u * a) b = 1 := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have hbpos : 0 < b := zero_lt_one.trans hb
  have hapos : 0 < a := pa_pos_of_ne_zero fun h0 ↦
    hb.ne' (hcop b (h0 ▸ dvd_zero b) dvd_rfl)
  obtain ⟨u', v, huv⟩ := exists_bezout_of_isCoprimeM hapos hbpos hcop
  refine ⟨paMod u' b, paMod_lt u' hbpos.ne', ?_⟩
  calc paMod (paMod u' b * a) b
      = paMod (paMod (paMod u' b) b * paMod a b) b := (paMod_mul_paMod _ _ _).symm
    _ = paMod (paMod u' b * paMod a b) b := by rw [paMod_paMod]
    _ = paMod (u' * a) b := paMod_mul_paMod u' a b
    _ = paMod (b * v + 1) b := by rw [huv, mul_comm v b]
    _ = paMod 1 b := paMod_mul_add 1 b v
    _ = 1 := paMod_eq_self_of_lt hb

/-- Generalized Euclid's lemma: if `IsCoprimeM a b` and `a ∣ b * c`, then `a ∣ c`. -/
theorem dvd_of_dvd_mul_of_isCoprimeM {a b c : M} (hcop : IsCoprimeM a b) (h : a ∣ b * c) :
    a ∣ c := by
  rcases eq_or_ne a 0 with rfl | ha
  · have hb1 : b = 1 := hcop b (dvd_zero b) dvd_rfl
    simpa [hb1] using h
  · rcases eq_or_ne b 0 with rfl | hb
    · rw [hcop a dvd_rfl (dvd_zero a)]; exact one_dvd c
    · obtain ⟨u, v, huv⟩ := exists_bezout_of_isCoprimeM
        (pa_pos_of_ne_zero ha) (pa_pos_of_ne_zero hb) hcop
      obtain ⟨k, hk⟩ := h
      exact pa_dvd_of_add_dvd (a := v * (b * c)) ⟨v * k, by rw [hk]; ring⟩
        ⟨u * c, by calc v * (b * c) + c = (v * b + 1) * c := by ring
          _ = a * (u * c) := by rw [← huv]; ring⟩

/-- Euclid's lemma: a prime dividing a product divides one of the factors. -/
theorem isPrimeM_dvd_mul {p a b : M} (hp : IsPrimeM p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases hpa : p ∣ a
  · exact Or.inl hpa
  · exact Or.inr (dvd_of_dvd_mul_of_isCoprimeM (isCoprimeM_of_isPrimeM_not_dvd hp hpa) h)

/-- If coprime elements `a` and `b` both divide `c`, then `a * b ∣ c`. -/
theorem mul_dvd_of_isCoprimeM {a b c : M} (hcop : IsCoprimeM a b) (ha : a ∣ c) (hb : b ∣ c) :
    a * b ∣ c := by
  obtain ⟨k, rfl⟩ := ha
  obtain ⟨m, hm⟩ := dvd_of_dvd_mul_of_isCoprimeM (isCoprimeM_symm hcop) hb
  exact ⟨m, by rw [hm, mul_assoc]⟩

/-- Two-modulus Chinese Remainder Theorem in `M ⊨ peanoTheory`. -/
theorem exists_crt_two {a b : M} (ha : 0 < a) (hb : 0 < b) (hcop : IsCoprimeM a b)
    (r₁ r₂ : M) (hr₁ : r₁ < a) (hr₂ : r₂ < b) :
    ∃ u : M, u < a * b ∧ paMod u a = r₁ ∧ paMod u b = r₂ := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨x, y, hxy⟩ := exists_bezout_of_isCoprimeM ha hb hcop
  obtain ⟨x', y', hxy'⟩ := exists_bezout_of_isCoprimeM hb ha (isCoprimeM_symm hcop)
  let u₀ := r₂ * (x * a) + r₁ * (x' * b)
  let u := paMod u₀ (a * b)
  have hab : 0 < a * b := mul_pos ha hb
  refine ⟨u, paMod_lt u₀ hab.ne', ?_, ?_⟩
  · rw [paMod_paMod_of_dvd u₀ (dvd_mul_right a b)]
    have hu₀ : u₀ = a * (r₂ * x + r₁ * y') + r₁ := by
      dsimp [u₀]; rw [show x' * b = y' * a + 1 from hxy']; ring
    rw [hu₀, paMod_mul_add, paMod_eq_self_of_lt hr₁]
  · rw [paMod_paMod_of_dvd u₀ (dvd_mul_left b a)]
    have hu₀ : u₀ = b * (r₂ * y + r₁ * x') + r₂ := by
      dsimp [u₀]; rw [show x * a = y * b + 1 from hxy]; ring
    rw [hu₀, paMod_mul_add, paMod_eq_self_of_lt hr₂]

end PrimesAndBezout

/-! ### 3. Prime Powers and Maximal Prime Powers Dividing `n` -/

section PrimePowers

/-- An element `q > 1` is a prime power if it has a unique prime divisor. -/
def IsPrimePowerM (q : M) : Prop :=
  1 < q ∧ ∃ p : M, IsPrimeM p ∧ p ∣ q ∧ ∀ r : M, IsPrimeM r → r ∣ q → r = p

omit [CompatibleArithmetic M] [M ⊨ FirstOrder.Arithmetic.peanoTheory] in
/-- Definitional equation for `IsPrimePowerM`. -/
theorem isPrimePowerM_def (q : M) :
    IsPrimePowerM q = (1 < q ∧ ∃ p : M, IsPrimeM p ∧ p ∣ q ∧ ∀ r : M, IsPrimeM r → r ∣ q → r = p) :=
  by rfl

omit [CompatibleArithmetic M] [M ⊨ FirstOrder.Arithmetic.peanoTheory] in
/-- Characterization of `IsPrimePowerM`. -/
theorem isPrimePowerM_iff {q : M} :
    IsPrimePowerM q ↔ 1 < q ∧ ∃ p : M, IsPrimeM p ∧ p ∣ q ∧ ∀ r : M, IsPrimeM r → r ∣ q → r = p :=
  Iff.rfl

/-- `q` is a maximal prime power dividing `n` if `q` is a prime power dividing `n` and `p * q ∤ n`
for its prime base `p`. -/
def IsMaxPrimePowerDvd (q n : M) : Prop :=
  IsPrimePowerM q ∧ q ∣ n ∧ ∀ p : M, IsPrimeM p → p ∣ q → ¬ (p * q ∣ n)

omit [CompatibleArithmetic M] [M ⊨ FirstOrder.Arithmetic.peanoTheory] in
/-- Definitional equation for `IsMaxPrimePowerDvd`. -/
theorem isMaxPrimePowerDvd_def (q n : M) :
    IsMaxPrimePowerDvd q n =
      (IsPrimePowerM q ∧ q ∣ n ∧ ∀ p : M, IsPrimeM p → p ∣ q → ¬ (p * q ∣ n)) := by rfl

omit [CompatibleArithmetic M] [M ⊨ FirstOrder.Arithmetic.peanoTheory] in
/-- Characterization of `IsMaxPrimePowerDvd`. -/
theorem isMaxPrimePowerDvd_iff {q n : M} :
    IsMaxPrimePowerDvd q n ↔
      IsPrimePowerM q ∧ q ∣ n ∧ ∀ p : M, IsPrimeM p → p ∣ q → ¬ (p * q ∣ n) := Iff.rfl

/-- The set of maximal prime powers dividing `n`. -/
def maxPrimePowers (n : M) : Set M :=
  {q : M | IsMaxPrimePowerDvd q n}

omit [CompatibleArithmetic M] [M ⊨ FirstOrder.Arithmetic.peanoTheory] in
/-- Definitional equation for `maxPrimePowers`. -/
theorem maxPrimePowers_def (n : M) :
    maxPrimePowers n = {q : M | IsMaxPrimePowerDvd q n} := by rfl

omit [CompatibleArithmetic M] [M ⊨ FirstOrder.Arithmetic.peanoTheory] in
/-- Membership characterization for `maxPrimePowers`. -/
@[simp] theorem mem_maxPrimePowers_iff {q n : M} :
    q ∈ maxPrimePowers n ↔ IsMaxPrimePowerDvd q n := Iff.rfl

omit [M ⊨ FirstOrder.Arithmetic.peanoTheory] in
private lemma realize_isPrimePowerF {α : Type*} {n : ℕ}
    (t : Language.arithmetic.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    (isPrimePowerF t).Realize v xs ↔ IsPrimePowerM (t.realize (Sum.elim v xs)) := by
  have hrel1 : ∀ y : M, t.realize (Sum.elim v (Fin.snoc xs y) ∘ Sum.map id Fin.castSucc) =
      t.realize (Sum.elim v xs) := fun y ↦ by
    congr 1; ext (a | i) <;> simp
  have hrel2 : ∀ y z : M,
      t.realize ((Sum.elim v (Fin.snoc (Fin.snoc xs y) z) ∘ Sum.map id Fin.castSucc) ∘
        Sum.map id Fin.castSucc) = t.realize (Sum.elim v xs) := fun y z ↦ by
    congr 1; ext (a | i) <;> simp
  simp only [isPrimePowerF, BoundedFormula.realize_inf, Term.realize_lt, realize_one,
    BoundedFormula.realize_ex, realize_isPrimeF, realize_dvdF, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, Function.comp_apply,
    Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc, Term.realize_relabel,
    hrel1, hrel2, isPrimePowerM_iff, and_imp, and_assoc]

omit [M ⊨ FirstOrder.Arithmetic.peanoTheory] in
private lemma realize_isMaxPrimePowerDvdF {α : Type*} {n : ℕ}
    (tq tn : Language.arithmetic.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    (isMaxPrimePowerDvdF tq tn).Realize v xs ↔
      IsMaxPrimePowerDvd (tq.realize (Sum.elim v xs)) (tn.realize (Sum.elim v xs)) := by
  have hrel : ∀ u : Language.arithmetic.Term (α ⊕ Fin n), ∀ y : M,
      u.realize (Sum.elim v (Fin.snoc xs y) ∘ Sum.map id Fin.castSucc) =
        u.realize (Sum.elim v xs) := fun u y ↦ by
    congr 1; ext (a | i) <;> simp
  simp only [isMaxPrimePowerDvdF, BoundedFormula.realize_inf, realize_isPrimePowerF,
    realize_dvdF, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_not, realize_isPrimeF, realize_mul, Function.comp_apply,
    Term.realize_var, Sum.elim_inr, Fin.snoc_last, Term.realize_relabel, hrel,
    isMaxPrimePowerDvd_iff, and_imp, and_assoc]

omit [CompatibleArithmetic M] [M ⊨ FirstOrder.Arithmetic.peanoTheory] in
/-- Every prime power has a unique prime divisor. -/
theorem isPrimePowerM_unique_prime {q : M} (hq : IsPrimePowerM q) :
    ∃! p : M, IsPrimeM p ∧ p ∣ q := by
  obtain ⟨_, p, hp, hpq, huniq⟩ := hq
  exact ⟨p, ⟨hp, hpq⟩, fun r ⟨hr, hrq⟩ ↦ huniq r hr hrq⟩

omit [CompatibleArithmetic M] [M ⊨ FirstOrder.Arithmetic.peanoTheory] in
/-- Every prime is a prime power. -/
theorem isPrimeM_isPrimePowerM {p : M} (hp : IsPrimeM p) : IsPrimePowerM p :=
  ⟨hp.1, p, hp, dvd_rfl, fun r hr hrp ↦ (hp.2 r hrp).resolve_left hr.1.ne'⟩

/-- Multiplying a prime power by its base prime yields a prime power. -/
theorem isPrimePowerM_mul_prime {q p : M} (hq : IsPrimePowerM q) (hp : IsPrimeM p) (hpq : p ∣ q) :
    IsPrimePowerM (p * q) := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have h1pq : 1 < p * q := by
    calc (1 : M) < p := hp.1
      _ = p * 1 := (mul_one p).symm
      _ < p * q := mul_lt_mul_of_pos_left hq.1 (zero_lt_one.trans hp.1)
  refine ⟨h1pq, p, hp, dvd_mul_right p q, fun r hr hrpq ↦ ?_⟩
  rcases isPrimeM_dvd_mul hr hrpq with hrp | hrq
  · exact (hp.2 r hrp).resolve_left hr.1.ne'
  · obtain ⟨p', _, _, huniq⟩ := hq.2
    exact (huniq r hr hrq).trans (huniq p hp hpq).symm

private lemma isPrimePowerM_of_dvd {q d : M} (hq : IsPrimePowerM q) (hd1 : 1 < d) (hdq : d ∣ q) :
    IsPrimePowerM d := by
  obtain ⟨p, hp, hpd⟩ := exists_prime_dvd hd1
  obtain ⟨p', _, _, huniq⟩ := hq.2
  refine ⟨hd1, p, hp, hpd, fun r hr hrd ↦ ?_⟩
  exact (huniq r hr (dvd_trans hrd hdq)).trans (huniq p hp (dvd_trans hpd hdq)).symm

/-- Two prime powers of the same prime `p` are comparable under divisibility. -/
theorem isPrimePowerM_dvd_or_dvd {p q₁ q₂ : M} (hp : IsPrimeM p) (hq₁ : IsPrimePowerM q₁)
    (hq₂ : IsPrimePowerM q₂) (hp₁ : p ∣ q₁) (hp₂ : p ∣ q₂) : q₁ ∣ q₂ ∨ q₂ ∣ q₁ := by
  let φ : Language.arithmetic.BoundedFormula Empty 2 :=
    (isPrimePowerF (&1) ⊓ dvdF (&0) (&1)) ⟹
      ∀' ((isPrimePowerF (&2) ⊓ dvdF (&0) (&2)) ⟹ (dvdF (&1) (&2) ⊔ dvdF (&2) (&1)))
  have hφ : ∀ q : M, φ.Realize Empty.elim (Fin.snoc ![p] q) ↔
      (IsPrimePowerM q → p ∣ q → ∀ q' : M, IsPrimePowerM q' → p ∣ q' → q ∣ q' ∨ q' ∣ q) := by
    intro q
    simp [φ, realize_isPrimePowerF, realize_dvdF]
  have hdef : (Set.univ : Set M).Definable₁ Language.arithmetic
      {q : M | IsPrimePowerM q → p ∣ q →
        ∀ q' : M, IsPrimePowerM q' → p ∣ q' → q ∣ q' ∨ q' ∣ q} := by
    simpa only [hφ] using definable₁_of_boundedFormula φ ![p]
  refine definable₁_strong_induction hdef (fun q ih hq hpq q' hq' hpq' ↦ ?_) q₁ hq₁ hp₁ q₂ hq₂ hp₂
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨a, rfl⟩ := hpq
  obtain ⟨b, rfl⟩ := hpq'
  have ha0 : a ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hq; exact (zero_lt_one.trans hq.1).ne rfl
  have hb0 : b ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hq'; exact (zero_lt_one.trans hq'.1).ne rfl
  rcases eq_or_ne a 1 with rfl | ha1
  · exact Or.inl ⟨b, by simp⟩
  · rcases eq_or_ne b 1 with rfl | hb1
    · exact Or.inr ⟨a, by simp⟩
    · have h1a : 1 < a := lt_of_le_of_ne (pa_one_le_of_pos (pa_pos_of_ne_zero ha0)) ha1.symm
      have h1b : 1 < b := lt_of_le_of_ne (pa_one_le_of_pos (pa_pos_of_ne_zero hb0)) hb1.symm
      have hqa : IsPrimePowerM a := isPrimePowerM_of_dvd hq h1a (dvd_mul_left a p)
      have hqb : IsPrimePowerM b := isPrimePowerM_of_dvd hq' h1b (dvd_mul_left b p)
      have hpa : p ∣ a := by
        obtain ⟨r, hr, hra⟩ := exists_prime_dvd h1a
        obtain ⟨p', _, _, huniq⟩ := hq.2
        have hrp : r = p := (huniq r hr (dvd_trans hra (dvd_mul_left a p))).trans
          (huniq p hp (dvd_mul_right p a)).symm
        exact hrp ▸ hra
      have hpb : p ∣ b := by
        obtain ⟨r, hr, hrb⟩ := exists_prime_dvd h1b
        obtain ⟨p', _, _, huniq⟩ := hq'.2
        have hrp : r = p := (huniq r hr (dvd_trans hrb (dvd_mul_left b p))).trans
          (huniq p hp (dvd_mul_right p b)).symm
        exact hrp ▸ hrb
      have halt : a < p * a := by
        simpa only [one_mul] using mul_lt_mul_of_pos_right hp.1 (pa_pos_of_ne_zero ha0)
      rcases ih a halt hqa hpa b hqb hpb with hab | hba
      · exact Or.inl (mul_dvd_mul_left p hab)
      · exact Or.inr (mul_dvd_mul_left p hba)

/-- For `n ≠ 0` and a prime `p ∣ n`, there is a unique maximal prime power `q` dividing `n`
with `p ∣ q`. -/
theorem exists_maxPrimePowerDvd_of_prime_dvd {n p : M} (hn : n ≠ 0) (hp : IsPrimeM p)
    (hpn : p ∣ n) : ∃! q : M, IsMaxPrimePowerDvd q n ∧ p ∣ q := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  let φ : Language.arithmetic.BoundedFormula Empty 3 :=
    isPrimePowerF (&2) ⊓ dvdF (&0) (&2) ⊓ dvdF (&2) (&1)
  have hφ : ∀ q : M, φ.Realize Empty.elim (Fin.snoc ![p, n] q) ↔
      IsPrimePowerM q ∧ p ∣ q ∧ q ∣ n := fun q ↦ by
    simp [φ, realize_isPrimePowerF, realize_dvdF, and_assoc]
  have hdef : (Set.univ : Set M).Definable₁ Language.arithmetic
      {q : M | IsPrimePowerM q ∧ p ∣ q ∧ q ∣ n} := by
    simpa only [hφ] using definable₁_of_boundedFormula φ ![p, n]
  obtain ⟨q, ⟨hqq, hpq, hqn⟩, hmax⟩ := definable₁_exists_greatest_of_bddAbove hdef
    ⟨p, isPrimeM_isPrimePowerM hp, dvd_rfl, hpn⟩ ⟨n, fun _ h ↦ pa_le_of_dvd hn h.2.2⟩
  have hqmax : IsMaxPrimePowerDvd q n := by
    refine ⟨hqq, hqn, fun r hr hrq hrqn ↦ ?_⟩
    obtain ⟨p', _, _, huniq⟩ := hqq.2
    have hrp : r = p := (huniq r hr hrq).trans (huniq p hp hpq).symm
    subst hrp
    have hle := hmax (r * q) ⟨isPrimePowerM_mul_prime hqq hr hrq, dvd_mul_right r q, hrqn⟩
    have hlt : q < r * q := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hr.1 (zero_lt_one.trans hqq.1)
    exact not_lt_of_ge hle hlt
  refine ⟨q, ⟨hqmax, hpq⟩, fun q' ⟨hq'max, hpq'⟩ ↦ ?_⟩
  rcases isPrimePowerM_dvd_or_dvd hp hq'max.1 hqq hpq' hpq with h1 | h2
  · obtain ⟨k, hk⟩ := h1
    rcases eq_or_ne k 1 with rfl | hk1
    · simpa using hk.symm
    · exfalso
      have hk0 : k ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero] at hk; exact (zero_lt_one.trans hqq.1).ne' hk
      obtain ⟨r, hr, hrk⟩ := exists_prime_dvd
        (lt_of_le_of_ne (pa_one_le_of_pos (pa_pos_of_ne_zero hk0)) hk1.symm)
      obtain ⟨p', _, _, huniq⟩ := hqq.2
      have hrp : r = p := (huniq r hr (dvd_trans hrk ⟨q', by rw [hk, mul_comm]⟩)).trans
        (huniq p hp hpq).symm
      subst hrp
      obtain ⟨m, rfl⟩ := hrk
      exact hq'max.2.2 r hr hpq' (dvd_trans ⟨m, by rw [hk]; ring⟩ hqn)
  · obtain ⟨k, hk⟩ := h2
    rcases eq_or_ne k 1 with rfl | hk1
    · simpa using hk
    · exfalso
      have hk0 : k ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero] at hk; exact (zero_lt_one.trans hq'max.1.1).ne' hk
      obtain ⟨r, hr, hrk⟩ := exists_prime_dvd
        (lt_of_le_of_ne (pa_one_le_of_pos (pa_pos_of_ne_zero hk0)) hk1.symm)
      obtain ⟨p', _, _, huniq⟩ := hq'max.1.2
      have hrp : r = p := (huniq r hr (dvd_trans hrk ⟨q, by rw [hk, mul_comm]⟩)).trans
        (huniq p hp hpq').symm
      subst hrp
      obtain ⟨m, rfl⟩ := hrk
      exact hqmax.2.2 r hr hpq (dvd_trans ⟨m, by rw [hk]; ring⟩ hq'max.2.1)

/-- Distinct maximal prime powers dividing `n ≠ 0` are coprime. -/
theorem isCoprimeM_of_isMaxPrimePowerDvd_ne {n q₁ q₂ : M} (hn : n ≠ 0)
    (h1 : IsMaxPrimePowerDvd q₁ n) (h2 : IsMaxPrimePowerDvd q₂ n) (hne : q₁ ≠ q₂) :
    IsCoprimeM q₁ q₂ := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  intro d hd1 hd2
  by_contra hdne1
  have hq1ne : q₁ ≠ 0 := (zero_lt_one.trans h1.1.1).ne'
  have hdne0 : d ≠ 0 := fun h0 ↦ hq1ne (zero_dvd_iff.mp (h0 ▸ hd1))
  obtain ⟨p, hp, hpd⟩ := exists_prime_dvd
    (lt_of_le_of_ne (pa_one_le_of_pos (pa_pos_of_ne_zero hdne0)) (Ne.symm hdne1))
  have hp1 : p ∣ q₁ := dvd_trans hpd hd1
  have hp2 : p ∣ q₂ := dvd_trans hpd hd2
  obtain ⟨q, _, huniq⟩ := exists_maxPrimePowerDvd_of_prime_dvd hn hp (dvd_trans hp1 h1.2.1)
  exact hne ((huniq q₁ ⟨h1, hp1⟩).trans (huniq q₂ ⟨h2, hp2⟩).symm)

/-- An element `q` is a maximal prime power dividing `n` iff `q` is a prime power dividing `n`
that is coprime to `paDiv n q`. -/
theorem isMaxPrimePowerDvd_iff_coprime_div {n q : M} :
    IsMaxPrimePowerDvd q n ↔ IsPrimePowerM q ∧ q ∣ n ∧ IsCoprimeM q (paDiv n q) := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  constructor
  · rintro ⟨hqq, hqn, hmax⟩
    refine ⟨hqq, hqn, fun d hdq hdm ↦ ?_⟩
    by_contra hd1
    have hqne : q ≠ 0 := (zero_lt_one.trans hqq.1).ne'
    have hdne : d ≠ 0 := fun h0 ↦ hqne (zero_dvd_iff.mp (h0 ▸ hdq))
    obtain ⟨p, hp, hpd⟩ := exists_prime_dvd
      (lt_of_le_of_ne (pa_one_le_of_pos (pa_pos_of_ne_zero hdne)) (Ne.symm hd1))
    have hpq : p ∣ q := dvd_trans hpd hdq
    obtain ⟨k, hk⟩ := dvd_trans hpd hdm
    have hmul := mul_paDiv_cancel hqne hqn
    exact hmax p hp hpq ⟨k, by rw [← hmul, hk]; ring⟩
  · rintro ⟨hqq, hqn, hcop⟩
    refine ⟨hqq, hqn, fun p hp hpq ⟨k, hk⟩ ↦ ?_⟩
    have hqne : q ≠ 0 := (zero_lt_one.trans hqq.1).ne'
    have hmul := mul_paDiv_cancel hqne hqn
    have hdiv : paDiv n q = p * k := pa_mul_left_cancel hqne (by rw [hmul, hk]; ring)
    exact hp.1.ne' (hcop p hpq ⟨k, hdiv⟩)

/-- Fundamental divisibility characterization: for `n ≠ 0`, `n ∣ x` iff every maximal prime power
dividing `n` divides `x`. -/
theorem dvd_iff_forall_isMaxPrimePowerDvd {n x : M} (hn : n ≠ 0) :
    n ∣ x ↔ ∀ q : M, IsMaxPrimePowerDvd q n → q ∣ x := by
  constructor
  · intro hnx q hq
    exact dvd_trans hq.2.1 hnx
  · let φ : Language.arithmetic.BoundedFormula Empty 2 :=
      (∼(&1 =' 0) ⊓ ∀' (isMaxPrimePowerDvdF (&2) (&1) ⟹ dvdF (&2) (&0))) ⟹ dvdF (&1) (&0)
    have hφ : ∀ m : M, φ.Realize Empty.elim (Fin.snoc ![x] m) ↔
        (m ≠ 0 → (∀ q : M, IsMaxPrimePowerDvd q m → q ∣ x) → m ∣ x) := fun m ↦ by
      simp [φ, realize_isMaxPrimePowerDvdF, realize_dvdF]
    have hdef : (Set.univ : Set M).Definable₁ Language.arithmetic
        {m : M | m ≠ 0 → (∀ q : M, IsMaxPrimePowerDvd q m → q ∣ x) → m ∣ x} := by
      simpa only [hφ] using definable₁_of_boundedFormula φ ![x]
    refine definable₁_strong_induction hdef (fun m ih hm hall ↦ ?_) n hn
    obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
    rcases eq_or_ne m 1 with rfl | hm1
    · exact one_dvd x
    · have h1m : 1 < m := lt_of_le_of_ne (pa_one_le_of_pos (pa_pos_of_ne_zero hm)) hm1.symm
      obtain ⟨p, hp, hpm⟩ := exists_prime_dvd h1m
      obtain ⟨q, ⟨hqmax, _⟩, _⟩ := exists_maxPrimePowerDvd_of_prime_dvd hm hp hpm
      have hqne : q ≠ 0 := (zero_lt_one.trans hqmax.1.1).ne'
      let m' := paDiv m q
      have hmul : q * m' = m := mul_paDiv_cancel hqne hqmax.2.1
      have hm'ne : m' ≠ 0 := fun h0 ↦ hm (by rw [← hmul, h0, mul_zero])
      have hm'lt : m' < m := by
        rw [← hmul]
        simpa only [one_mul] using mul_lt_mul_of_pos_right hqmax.1.1 (pa_pos_of_ne_zero hm'ne)
      have hcop_qm' : IsCoprimeM q m' :=
        (isMaxPrimePowerDvd_iff_coprime_div.mp hqmax).2.2
      have hm'dvd : m' ∣ x := ih m' hm'lt hm'ne fun q' hq' ↦ by
        refine hall q' ⟨hq'.1, dvd_trans hq'.2.1 ⟨q, by rw [← hmul, mul_comm]⟩, ?_⟩
        intro r hr hrq' hrq'm
        have hrm' : r ∣ m' := dvd_trans hrq' hq'.2.1
        have hcop_rq : IsCoprimeM r q := isCoprimeM_of_isPrimeM_not_dvd hr fun hrq ↦
          hr.1.ne' (hcop_qm' r hrq hrm')
        have hcop_q'q : IsCoprimeM q' q := fun d hdq' hdq ↦ by
          by_contra hd1
          have hq'ne : q' ≠ 0 := (zero_lt_one.trans hq'.1.1).ne'
          have hd0 : d ≠ 0 := fun h0 ↦ hq'ne (zero_dvd_iff.mp (h0 ▸ hdq'))
          obtain ⟨s, hs, hsd⟩ := exists_prime_dvd
            (lt_of_le_of_ne (pa_one_le_of_pos (pa_pos_of_ne_zero hd0)) (Ne.symm hd1))
          obtain ⟨p', _, _, huniq⟩ := hq'.1.2
          have hsr : s = r := (huniq s hs (dvd_trans hsd hdq')).trans (huniq r hr hrq').symm
          exact hs.1.ne' (hcop_rq s (hsr ▸ dvd_rfl) (dvd_trans hsd hdq))
        have hcop_prod : IsCoprimeM (r * q') q := fun d hdp hdq ↦ by
          by_contra hd1
          have hd0 : d ≠ 0 := fun h0 ↦ hqne (zero_dvd_iff.mp (h0 ▸ hdq))
          obtain ⟨s, hs, hsd⟩ := exists_prime_dvd
            (lt_of_le_of_ne (pa_one_le_of_pos (pa_pos_of_ne_zero hd0)) (Ne.symm hd1))
          rcases isPrimeM_dvd_mul hs (dvd_trans hsd hdp) with hsr | hsq'
          · exact hs.1.ne' (hcop_rq s hsr (dvd_trans hsd hdq))
          · exact hs.1.ne' (hcop_q'q s hsq' (dvd_trans hsd hdq))
        exact hq'.2.2 r hr hrq'
          (dvd_of_dvd_mul_of_isCoprimeM hcop_prod (hmul ▸ hrq'm))
      rw [← hmul]
      exact mul_dvd_of_isCoprimeM hcop_qm' (hall q hqmax) hm'dvd

/-- Congruence modulo `n ≠ 0` reduces to simultaneous congruence modulo all maximal prime powers
dividing `n`. -/
theorem paMod_eq_iff_forall_isMaxPrimePowerDvd {n x y : M} (hn : n ≠ 0) :
    paMod x n = paMod y n ↔ ∀ q : M, IsMaxPrimePowerDvd q n → paMod x q = paMod y q := by
  rcases le_total x y with hxy | hyx
  · rw [paMod_eq_paMod_iff_dvd_diff hxy, dvd_iff_forall_isMaxPrimePowerDvd hn]
    exact forall₂_congr fun q _ ↦ (paMod_eq_paMod_iff_dvd_diff hxy).symm
  · rw [eq_comm, paMod_eq_paMod_iff_dvd_diff hyx, dvd_iff_forall_isMaxPrimePowerDvd hn]
    exact forall₂_congr fun q _ ↦ by rw [eq_comm, paMod_eq_paMod_iff_dvd_diff hyx]

end PrimePowers

/-! ### 4. Definable Products, PA-CRT, and $\Delta_0$-CRT (Theorem 3.1) -/

section DefinableCRT

/-- `IsCoprimeProd A f P` asserts that `P > 0` has the universal divisibility property of the
product $\prod_{a \in A} f(a)$. -/
def IsCoprimeProd (A : Set M) (f : M → M) (P : M) : Prop :=
  0 < P ∧ ∀ x : M, (∀ a ∈ A, f a ∣ x) ↔ P ∣ x

omit [CompatibleArithmetic M] [M ⊨ FirstOrder.Arithmetic.peanoTheory] in
/-- Definitional equation for `IsCoprimeProd`. -/
theorem isCoprimeProd_def (A : Set M) (f : M → M) (P : M) :
    IsCoprimeProd A f P = (0 < P ∧ ∀ x : M, (∀ a ∈ A, f a ∣ x) ↔ P ∣ x) := by rfl

omit [CompatibleArithmetic M] [M ⊨ FirstOrder.Arithmetic.peanoTheory] in
/-- Characterization of `IsCoprimeProd`. -/
theorem isCoprimeProd_iff {A : Set M} {f : M → M} {P : M} :
    IsCoprimeProd A f P ↔ 0 < P ∧ ∀ x : M, (∀ a ∈ A, f a ∣ x) ↔ P ∣ x := Iff.rfl

/-- The product `P` satisfying `IsCoprimeProd A f P` is unique. -/
theorem isCoprimeProd_unique {A : Set M} {f : M → M} {P₁ P₂ : M}
    (h1 : IsCoprimeProd A f P₁) (h2 : IsCoprimeProd A f P₂) : P₁ = P₂ :=
  pa_dvd_antisymm
    ((h1.2 P₂).mp ((h2.2 P₂).mpr dvd_rfl))
    ((h2.2 P₁).mp ((h1.2 P₁).mpr dvd_rfl))

omit [CompatibleArithmetic M] [M ⊨ FirstOrder.Arithmetic.peanoTheory] in
/-- Any common multiple `w` of `{f a | a ∈ A}` is divisible by `P`. -/
theorem isCoprimeProd_dvd_of_forall_dvd {A : Set M} {f : M → M} {P w : M}
    (hP : IsCoprimeProd A f P) (hw : ∀ a ∈ A, f a ∣ w) : P ∣ w :=
  (hP.2 w).mp hw

/-- For `n ≠ 0`, `n` is the coprime product of `maxPrimePowers n`. -/
theorem isCoprimeProd_maxPrimePowers {n : M} (hn : n ≠ 0) :
    IsCoprimeProd (maxPrimePowers n) id n :=
  ⟨pa_pos_of_ne_zero hn, fun _ ↦ (dvd_iff_forall_isMaxPrimePowerDvd hn).symm⟩

private lemma isCoprimeProd_empty (f : M → M) : IsCoprimeProd (∅ : Set M) f 1 := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  exact ⟨zero_lt_one, fun x ↦ ⟨fun _ ↦ one_dvd x, fun _ _ ha ↦ ha.elim⟩⟩

private lemma isCoprimeM_of_isCoprimeProd {A : Set M} {f : M → M} {P c : M}
    (hP : IsCoprimeProd A f P) (hcop : ∀ a ∈ A, IsCoprimeM (f a) c) : IsCoprimeM P c := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  intro d hdP hdc
  by_contra hd1
  have hd0 : d ≠ 0 := fun h0 ↦ hP.1.ne' (zero_dvd_iff.mp (h0 ▸ hdP))
  obtain ⟨p, hp, hpd⟩ := exists_prime_dvd
    (lt_of_le_of_ne (pa_one_le_of_pos (pa_pos_of_ne_zero hd0)) (Ne.symm hd1))
  have hpP : p ∣ P := dvd_trans hpd hdP
  have hpc : p ∣ c := dvd_trans hpd hdc
  have hpne : p ≠ 0 := (zero_lt_one.trans hp.1).ne'
  let m := paDiv P p
  have hmul : p * m = P := mul_paDiv_cancel hpne hpP
  have hm0 : m ≠ 0 := fun h0 ↦ hP.1.ne' (by rw [← hmul, h0, mul_zero])
  have hmlt : m < P := by
    rw [← hmul]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hp.1 (pa_pos_of_ne_zero hm0)
  have hnot : ¬ P ∣ m := fun h ↦ not_lt_of_ge (pa_le_of_dvd hm0 h) hmlt
  have hex : ∃ a ∈ A, ¬ f a ∣ m := by
    by_contra hall; push Not at hall
    exact hnot ((hP.2 m).mp hall)
  obtain ⟨a, haA, hfam⟩ := hex
  have hfaP : f a ∣ p * m := hmul ▸ (hP.2 P).mpr dvd_rfl a haA
  have hpfa : p ∣ f a := by
    by_contra hnd
    exact hfam (dvd_of_dvd_mul_of_isCoprimeM
      (isCoprimeM_symm (isCoprimeM_of_isPrimeM_not_dvd hp hnd)) hfaP)
  exact hp.1.ne' (hcop a haA p hpfa hpc)

private lemma isCoprimeProd_insert {A : Set M} {f : M → M} {P b : M}
    (hP : IsCoprimeProd A f P) (hfb : 0 < f b) (hcop : ∀ a ∈ A, IsCoprimeM (f a) (f b)) :
    IsCoprimeProd (insert b A) f (P * f b) := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  refine ⟨mul_pos hP.1 hfb, fun x ↦ ⟨fun hx ↦ ?_, fun hx a ha ↦ ?_⟩⟩
  · exact mul_dvd_of_isCoprimeM (isCoprimeM_of_isCoprimeProd hP hcop)
      ((hP.2 x).mp fun a ha ↦ hx a (Set.mem_insert_of_mem b ha)) (hx b (Set.mem_insert b A))
  · rcases Set.mem_insert_iff.mp ha with rfl | haA
    · exact dvd_trans (dvd_mul_left (f a) P) hx
    · exact (hP.2 x).mpr (dvd_trans (dvd_mul_right P (f b)) hx) a haA

private def embed1 {α : Type*} {n : ℕ} (φ : Language.arithmetic.Formula (α ⊕ Fin 1))
    (i : Fin n) : Language.arithmetic.BoundedFormula (α ⊕ Fin 1) n :=
  (BoundedFormula.relabel (n := n)
    (fun | Sum.inl a => Sum.inl (Sum.inl a) | Sum.inr _ => Sum.inr i) φ).castLE
    (Nat.add_zero n).le

omit [M ⊨ FirstOrder.Arithmetic.peanoTheory] in
private lemma realize_embed1 {α : Type*} {n : ℕ} (φ : Language.arithmetic.Formula (α ⊕ Fin 1))
    (i : Fin n) (v : α → M) (w : Fin 1 → M) (xs : Fin n → M) :
    (embed1 φ i).Realize (Sum.elim v w) xs ↔ φ.Realize (Sum.elim v ![xs i]) := by
  simp only [embed1, Formula.Realize, BoundedFormula.realize_castLE_of_eq (Nat.add_zero n),
    BoundedFormula.realize_relabel]
  refine iff_of_eq (congr_arg₂ (BoundedFormula.Realize φ) ?_ (Subsingleton.elim _ _))
  ext (a | k)
  · rfl
  · fin_cases k; rfl

private def embed2 {α : Type*} {n : ℕ} (φ : Language.arithmetic.Formula (α ⊕ Fin 2))
    (i j : Fin n) : Language.arithmetic.BoundedFormula (α ⊕ Fin 1) n :=
  (BoundedFormula.relabel (n := n)
    (fun | Sum.inl a => Sum.inl (Sum.inl a)
         | Sum.inr k => if k = 0 then Sum.inr i else Sum.inr j) φ).castLE
    (Nat.add_zero n).le

omit [M ⊨ FirstOrder.Arithmetic.peanoTheory] in
private lemma realize_embed2 {α : Type*} {n : ℕ} (φ : Language.arithmetic.Formula (α ⊕ Fin 2))
    (i j : Fin n) (v : α → M) (w : Fin 1 → M) (xs : Fin n → M) :
    (embed2 φ i j).Realize (Sum.elim v w) xs ↔ φ.Realize (Sum.elim v ![xs i, xs j]) := by
  simp only [embed2, Formula.Realize, BoundedFormula.realize_castLE_of_eq (Nat.add_zero n),
    BoundedFormula.realize_relabel]
  refine iff_of_eq (congr_arg₂ (BoundedFormula.Realize φ) ?_ (Subsingleton.elim _ _))
  ext (a | k)
  · rfl
  · fin_cases k <;> rfl

/-- General definable Chinese Remainder Theorem in a model of $\mathsf{PA}$: for any bounded
definable set `A` and definable functions `f, r` with pairwise coprime moduli `f(a)` and
`r(a) < f(a)` on `A`, there exist `P` satisfying `IsCoprimeProd A f P` and `u < P` solving
`paMod u (f a) = r a` for all `a ∈ A`. -/
theorem pa_crt_definable {S A : Set M} {f r : M → M}
    (hA : S.Definable₁ Language.arithmetic A) (hbdd : ∃ B : M, ∀ a ∈ A, a ≤ B)
    (hf : S.Definable₂ Language.arithmetic {p : M × M | f p.1 = p.2})
    (hr : S.Definable₂ Language.arithmetic {p : M × M | r p.1 = p.2})
    (hcop : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → IsCoprimeM (f a₁) (f a₂))
    (hlt : ∀ a ∈ A, r a < f a) :
    ∃ P : M, IsCoprimeProd A f P ∧ ∃ u : M, u < P ∧ ∀ a ∈ A, paMod u (f a) = r a := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  rw [Set.Definable₁, Set.definable_iff_exists_formula_sum] at hA
  rw [Set.Definable₂, Set.definable_iff_exists_formula_sum] at hf hr
  obtain ⟨φA, hφA⟩ := hA
  obtain ⟨φf, hφf⟩ := hf
  obtain ⟨φr, hφr⟩ := hr
  have hA_iff : ∀ a : M, a ∈ A ↔ φA.Realize (Sum.elim Subtype.val ![a]) := fun a ↦ by
    have : ![a] ∈ ({v : Fin 1 → M | v 0 ∈ A} : Set (Fin 1 → M)) ↔ a ∈ A := by simp
    rw [← this, hφA]; rfl
  have hf_iff : ∀ a y : M, f a = y ↔ φf.Realize (Sum.elim Subtype.val ![a, y]) := fun a y ↦ by
    have : ![a, y] ∈ ({v : Fin 2 → M | (v 0, v 1) ∈ {p : M × M | f p.1 = p.2}} :
        Set (Fin 2 → M)) ↔ f a = y := by simp
    rw [← this, hφf]; rfl
  have hr_iff : ∀ a z : M, r a = z ↔ φr.Realize (Sum.elim Subtype.val ![a, z]) := fun a z ↦ by
    have : ![a, z] ∈ ({v : Fin 2 → M | (v 0, v 1) ∈ {p : M × M | r p.1 = p.2}} :
        Set (Fin 2 → M)) ↔ r a = z := by simp
    rw [← this, hφr]; rfl
  let kT3 : Language.arithmetic.Term ((S ⊕ Fin 1) ⊕ Fin 3) := Term.var (.inl (.inr 0))
  let prodF : Language.arithmetic.BoundedFormula (S ⊕ Fin 1) 1 :=
    Term.lt (L := Language.arithmetic) 0 (&0) ⊓
      ∀' ((∀' ((embed1 φA 2 ⊓ Term.lt (L := Language.arithmetic) (&2) kT3) ⟹
        ∀' (embed2 φf 2 3 ⟹ dvdF (&3) (&1)))) ⇔ dvdF (&0) (&1))
  let solF : Language.arithmetic.BoundedFormula (S ⊕ Fin 1) 2 :=
    Term.lt (L := Language.arithmetic) (&1) (&0) ⊓
      ∀' ((embed1 φA 2 ⊓ Term.lt (L := Language.arithmetic) (&2) kT3) ⟹
        ∀' (embed2 φf 2 3 ⟹
          ∀' (embed2 φr 2 4 ⟹
            (Term.lt (L := Language.arithmetic) (&4) (&3) ⊓
              ∃' (&1 =' (&3 * &5 + &4))))))
  let Φ : Language.arithmetic.Formula (S ⊕ Fin 1) := ∃' (prodF ⊓ ∃' solF)
  let Pred : Set M := {k : M | ∃ P : M, IsCoprimeProd {a ∈ A | a < k} f P ∧
    ∃ u : M, u < P ∧ ∀ a ∈ A, a < k → paMod u (f a) = r a}
  have hPred_def : S.Definable₁ Language.arithmetic Pred := by
    rw [Set.Definable₁, Set.definable_iff_exists_formula_sum]
    refine ⟨Φ, ?_⟩
    ext v
    have h1_0 : ∀ a : M, (Fin.snoc (default : Fin 0 → M) a : Fin 1 → M) 0 = a :=
      fun _ ↦ by simp [Fin.snoc]
    have h2_0 : ∀ (g : Fin 1 → M) (b : M), (Fin.snoc g b : Fin 2 → M) 0 = g 0 :=
      fun _ _ ↦ by simp [Fin.snoc]
    have h2_1 : ∀ (g : Fin 1 → M) (b : M), (Fin.snoc g b : Fin 2 → M) 1 = b :=
      fun _ _ ↦ by simp [Fin.snoc]
    have h3_1 : ∀ (g : Fin 2 → M) (c : M), (Fin.snoc g c : Fin 3 → M) 1 = g 1 :=
      fun _ _ ↦ by simp [Fin.snoc]
    have h3_2 : ∀ (g : Fin 2 → M) (c : M), (Fin.snoc g c : Fin 3 → M) 2 = c :=
      fun _ _ ↦ by simp [Fin.snoc]
    have h4_1 : ∀ (g : Fin 3 → M) (d : M), (Fin.snoc g d : Fin 4 → M) 1 = g 1 :=
      fun _ _ ↦ by simp [Fin.snoc]
    have h4_2 : ∀ (g : Fin 3 → M) (d : M), (Fin.snoc g d : Fin 4 → M) 2 = g 2 :=
      fun _ _ ↦ by simp [Fin.snoc]; rfl
    have h4_3 : ∀ (g : Fin 3 → M) (d : M), (Fin.snoc g d : Fin 4 → M) 3 = d :=
      fun _ _ ↦ by simp [Fin.snoc]
    have h5_1 : ∀ (g : Fin 4 → M) (e : M), (Fin.snoc g e : Fin 5 → M) 1 = g 1 :=
      fun _ _ ↦ by simp [Fin.snoc]
    have h5_2 : ∀ (g : Fin 4 → M) (e : M), (Fin.snoc g e : Fin 5 → M) 2 = g 2 :=
      fun _ _ ↦ by simp [Fin.snoc]; rfl
    have h5_3 : ∀ (g : Fin 4 → M) (e : M), (Fin.snoc g e : Fin 5 → M) 3 = g 3 :=
      fun _ _ ↦ by simp [Fin.snoc]; rfl
    have h5_4 : ∀ (g : Fin 4 → M) (e : M), (Fin.snoc g e : Fin 5 → M) 4 = e :=
      fun _ _ ↦ by simp [Fin.snoc]
    have h6_1 : ∀ (g : Fin 5 → M) (k : M), (Fin.snoc g k : Fin 6 → M) 1 = g 1 :=
      fun _ _ ↦ by simp [Fin.snoc]
    have h6_3 : ∀ (g : Fin 5 → M) (k : M), (Fin.snoc g k : Fin 6 → M) 3 = g 3 :=
      fun _ _ ↦ by simp [Fin.snoc]; rfl
    have h6_4 : ∀ (g : Fin 5 → M) (k : M), (Fin.snoc g k : Fin 6 → M) 4 = g 4 :=
      fun _ _ ↦ by simp [Fin.snoc]; rfl
    have h6_5 : ∀ (g : Fin 5 → M) (k : M), (Fin.snoc g k : Fin 6 → M) 5 = k :=
      fun _ _ ↦ by simp [Fin.snoc]
    simp only [Set.mem_ofPred_eq, Pred, isCoprimeProd_iff]
    rw [Formula.Realize]
    simp only [Φ, prodF, solF, kT3, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_iff,
      BoundedFormula.realize_bdEqual, Term.realize_lt, realize_mul, realize_add,
      Function.comp_apply, Term.realize_var, realize_zero, realize_dvdF, realize_embed1,
      realize_embed2, Sum.elim_inl, Sum.elim_inr, h6_1, h6_3, h6_4, h6_5, h5_1, h5_2, h5_3, h5_4,
      h4_1, h4_2, h4_3, h3_1, h3_2, h2_0, h2_1, h1_0, ← hA_iff, ← hf_iff, ← hr_iff]
    refine exists_congr fun P ↦ and_congr ?_ (exists_congr fun u ↦ and_congr_right fun _ ↦ ?_)
    · refine and_congr_right fun _ ↦ forall_congr' fun x ↦ iff_congr ?_ Iff.rfl
      constructor
      · intro h a ⟨haA, hak⟩ y hy; rw [← hy]; exact h a ⟨haA, hak⟩
      · intro h a ⟨haA, hak⟩; exact h a ⟨haA, hak⟩ (f a) rfl
    · constructor
      · intro h a ⟨haA, hak⟩ y hy z hz
        subst hy; subst hz
        have hlt' : r a < f a := hlt a haA
        have hfa0 : f a ≠ 0 := (lt_of_le_of_lt zero_le hlt').ne'
        refine ⟨hlt', paDiv u (f a), ?_⟩
        rw [← h a haA hak, paDiv_add_paMod u hfa0]
      · intro h a haA hak
        obtain ⟨hlt', q, hq⟩ := h a ⟨haA, hak⟩ (f a) rfl (r a) rfl
        exact (paDiv_mod_unique hq hlt').2
  have h0 : (0 : M) ∈ Pred := by
    refine ⟨1, ?_, 0, zero_lt_one, fun a _ ha0 ↦ absurd ha0 (not_lt_of_ge zero_le)⟩
    have hempty : {a ∈ A | a < (0 : M)} = ∅ := Set.eq_empty_of_forall_notMem fun a ha ↦
      not_lt_of_ge zero_le ha.2
    rw [hempty]
    exact isCoprimeProd_empty f
  have hstep : ∀ k ∈ Pred, k + 1 ∈ Pred := by
    rintro k ⟨P, hP, u, hu, hmod⟩
    by_cases hkA : k ∈ A
    · have hset : {a ∈ A | a < k + 1} = insert k {a ∈ A | a < k} := by
        ext a
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Order.lt_add_one_iff]
        constructor
        · rintro ⟨haA, hak⟩
          rcases lt_or_eq_of_le hak with hlt' | rfl
          · exact Or.inr ⟨haA, hlt'⟩
          · exact Or.inl rfl
        · rintro (rfl | ⟨haA, hlt'⟩)
          · exact ⟨hkA, le_rfl⟩
          · exact ⟨haA, hlt'.le⟩
      have hfk_pos : 0 < f k := lt_of_le_of_lt zero_le (hlt k hkA)
      have hcop_k : ∀ a ∈ {a ∈ A | a < k}, IsCoprimeM (f a) (f k) := fun a ⟨haA, hak⟩ ↦
        hcop a haA k hkA hak.ne
      have hP' : IsCoprimeProd {a ∈ A | a < k + 1} f (P * f k) :=
        hset ▸ isCoprimeProd_insert hP hfk_pos hcop_k
      obtain ⟨u', hu'lt, hu'P, hu'fk⟩ := exists_crt_two hP.1 hfk_pos
        (isCoprimeM_of_isCoprimeProd hP hcop_k) u (r k) hu (hlt k hkA)
      refine ⟨P * f k, hP', u', hu'lt, fun a haA hak1 ↦ ?_⟩
      rcases lt_or_eq_of_le (Order.lt_add_one_iff.mp hak1) with hak | rfl
      · have hfaP : f a ∣ P := (hP.2 P).mpr dvd_rfl a ⟨haA, hak⟩
        rw [← paMod_paMod_of_dvd u' hfaP, hu'P, hmod a haA hak]
      · exact hu'fk
    · have hset : {a ∈ A | a < k + 1} = {a ∈ A | a < k} := by
        ext a
        simp only [Set.mem_ofPred_eq, Order.lt_add_one_iff]
        exact and_congr_right fun haA ↦
          ⟨fun hle ↦ lt_of_le_of_ne hle fun h ↦ hkA (h ▸ haA), le_of_lt⟩
      refine ⟨P, hset ▸ hP, u, hu, fun a haA hak1 ↦ ?_⟩
      exact hmod a haA (lt_of_le_of_ne (Order.lt_add_one_iff.mp hak1) fun h ↦ hkA (h ▸ haA))
  obtain ⟨B, hB⟩ := hbdd
  have hB1 := definable₁_induction hPred_def h0 hstep (B + 1)
  have hset_all : {a ∈ A | a < B + 1} = A := by
    ext a
    simp only [Set.mem_ofPred_eq, Order.lt_add_one_iff, and_iff_left_iff_imp]
    exact hB a
  obtain ⟨P, hP, u, hu, hmod⟩ := hB1
  exact ⟨P, hset_all ▸ hP, u, hu, fun a haA ↦ hmod a haA (Order.lt_add_one_iff.mpr (hB a haA))⟩

/-- A subset `A : Set M` is $\Delta_0$-definable with parameters from `S` if it is realized by an
`IsOrderDelta0` formula in `Language.arithmetic`. -/
def IsDelta0Definable₁ (S A : Set M) : Prop :=
  ∃ φ : Language.arithmetic.Formula (S ⊕ Fin 1),
    φ.IsOrderDelta0 ∧ ∀ x : M, x ∈ A ↔ φ.Realize (Sum.elim Subtype.val ![x])

omit [M ⊨ FirstOrder.Arithmetic.peanoTheory] in
/-- Definitional equation for `IsDelta0Definable₁`. -/
theorem isDelta0Definable₁_def (S A : Set M) :
    IsDelta0Definable₁ S A = (∃ φ : Language.arithmetic.Formula (S ⊕ Fin 1),
      φ.IsOrderDelta0 ∧ ∀ x : M, x ∈ A ↔ φ.Realize (Sum.elim Subtype.val ![x])) := by rfl

omit [M ⊨ FirstOrder.Arithmetic.peanoTheory] in
/-- Characterization of `IsDelta0Definable₁`. -/
theorem isDelta0Definable₁_iff {S A : Set M} :
    IsDelta0Definable₁ S A ↔ ∃ φ : Language.arithmetic.Formula (S ⊕ Fin 1),
      φ.IsOrderDelta0 ∧ ∀ x : M, x ∈ A ↔ φ.Realize (Sum.elim Subtype.val ![x]) := Iff.rfl

/-- A function `f : M → M` is $\Delta_0$-definable with parameters from `S` if its graph is
realized by an `IsOrderDelta0` formula in `Language.arithmetic`. -/
def IsDelta0DefinableFun (S : Set M) (f : M → M) : Prop :=
  ∃ φ : Language.arithmetic.Formula (S ⊕ Fin 2),
    φ.IsOrderDelta0 ∧ ∀ x y : M, f x = y ↔ φ.Realize (Sum.elim Subtype.val ![x, y])

omit [M ⊨ FirstOrder.Arithmetic.peanoTheory] in
/-- Definitional equation for `IsDelta0DefinableFun`. -/
theorem isDelta0DefinableFun_def (S : Set M) (f : M → M) :
    IsDelta0DefinableFun S f = (∃ φ : Language.arithmetic.Formula (S ⊕ Fin 2),
      φ.IsOrderDelta0 ∧ ∀ x y : M, f x = y ↔ φ.Realize (Sum.elim Subtype.val ![x, y])) := by rfl

omit [M ⊨ FirstOrder.Arithmetic.peanoTheory] in
/-- Characterization of `IsDelta0DefinableFun`. -/
theorem isDelta0DefinableFun_iff {S : Set M} {f : M → M} :
    IsDelta0DefinableFun S f ↔ ∃ φ : Language.arithmetic.Formula (S ⊕ Fin 2),
      φ.IsOrderDelta0 ∧ ∀ x y : M, f x = y ↔ φ.Realize (Sum.elim Subtype.val ![x, y]) := Iff.rfl

omit [M ⊨ FirstOrder.Arithmetic.peanoTheory] in
/-- Every $\Delta_0$-definable subset is definable. -/
theorem IsDelta0Definable₁.definable₁ {S A : Set M} (h : IsDelta0Definable₁ S A) :
    S.Definable₁ Language.arithmetic A := by
  obtain ⟨φ, _, hφ⟩ := h
  rw [Set.Definable₁, Set.definable_iff_exists_formula_sum]
  refine ⟨φ, ?_⟩
  ext v
  have hv : v = ![v 0] := by ext i; fin_cases i; rfl
  rw [hv]; exact hφ (v 0)

omit [M ⊨ FirstOrder.Arithmetic.peanoTheory] in
/-- Every $\Delta_0$-definable function has a definable graph. -/
theorem IsDelta0DefinableFun.definable₂_graph {S : Set M} {f : M → M}
    (h : IsDelta0DefinableFun S f) :
    S.Definable₂ Language.arithmetic {p : M × M | f p.1 = p.2} := by
  obtain ⟨φ, _, hφ⟩ := h
  rw [Set.Definable₂, Set.definable_iff_exists_formula_sum]
  refine ⟨φ, ?_⟩
  ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv]; exact hφ (v 0) (v 1)

/-- **$\Delta_0$-CRT**: for a bounded $\Delta_0$-definable set `A`, $\Delta_0$-definable
functions `f, r` with pairwise coprime `f(a)` and `r(a) < f(a)` on `A`, and a common multiple `w`
of `f(A)`, there exist `P` satisfying `IsCoprimeProd A f P` with `P ∣ w` and `u < P` solving
`paMod u (f a) = r a` for all `a ∈ A`. -/
theorem thm_delta0_crt {S A : Set M} {f r : M → M} {w : M}
    (hA : IsDelta0Definable₁ S A) (hbdd : ∃ B : M, ∀ a ∈ A, a ≤ B)
    (hf : IsDelta0DefinableFun S f) (hr : IsDelta0DefinableFun S r)
    (hcop : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → IsCoprimeM (f a₁) (f a₂))
    (hlt : ∀ a ∈ A, r a < f a) (hw : ∀ a ∈ A, f a ∣ w) :
    ∃ P u : M, IsCoprimeProd A f P ∧ P ∣ w ∧ u < P ∧ ∀ a ∈ A, paMod u (f a) = r a := by
  obtain ⟨P, hP, u, hu, hmod⟩ :=
    pa_crt_definable hA.definable₁ hbdd hf.definable₂_graph hr.definable₂_graph hcop hlt
  exact ⟨P, u, hP, isCoprimeProd_dvd_of_forall_dvd hP hw, hu, hmod⟩

omit [M ⊨ FirstOrder.Arithmetic.peanoTheory] in
/-- The set `maxPrimePowers n` is definable over any parameter set containing `n`. -/
theorem definable₁_maxPrimePowers {S : Set M} {n : M} (hn : n ∈ S) :
    S.Definable₁ Language.arithmetic (maxPrimePowers n) := by
  rw [Set.Definable₁, Set.definable_iff_exists_formula_sum]
  refine ⟨isMaxPrimePowerDvdF (Term.var (.inl (.inr 0))) (Term.var (.inl (.inl ⟨n, hn⟩))), ?_⟩
  ext v
  simp [Formula.Realize, realize_isMaxPrimePowerDvdF, maxPrimePowers_def]

/-- Specialized CRT on `maxPrimePowers n`: for `n ≠ 0` and any definable function `r : M → M` with
`r q < q` on `maxPrimePowers n`, there exists a unique `u < n` such that `paMod u q = r q` for
every maximal prime power `q` dividing `n`. -/
theorem crt_maxPrimePowers {S : Set M} {n : M} (hn : n ≠ 0) {r : M → M}
    (hr : S.Definable₂ Language.arithmetic {p : M × M | r p.1 = p.2})
    (hlt : ∀ q : M, IsMaxPrimePowerDvd q n → r q < q) :
    ∃! u : M, u < n ∧ ∀ q : M, IsMaxPrimePowerDvd q n → paMod u q = r q := by
  let S' := insert n S
  have hA : S'.Definable₁ Language.arithmetic (maxPrimePowers n) :=
    definable₁_maxPrimePowers (Set.mem_insert n S)
  have hbdd : ∃ B : M, ∀ q ∈ maxPrimePowers n, q ≤ B :=
    ⟨n, fun _ hq ↦ pa_le_of_dvd hn hq.2.1⟩
  have hf : S'.Definable₂ Language.arithmetic {p : M × M | id p.1 = p.2} :=
    Set.Definable.diagonal Language.arithmetic S'
  have hr' : S'.Definable₂ Language.arithmetic {p : M × M | r p.1 = p.2} :=
    hr.mono (Set.subset_insert n S)
  obtain ⟨P, hP, u, hu, hmod⟩ := pa_crt_definable hA hbdd hf hr'
    (fun _ h1 _ h2 hne ↦ isCoprimeM_of_isMaxPrimePowerDvd_ne hn h1 h2 hne) hlt
  have hPn : P = n := isCoprimeProd_unique hP (isCoprimeProd_maxPrimePowers hn)
  subst P
  refine ⟨u, ⟨hu, hmod⟩, fun u' ⟨hu', hmod'⟩ ↦ ?_⟩
  have hmod_eq : paMod u' n = paMod u n :=
    (paMod_eq_iff_forall_isMaxPrimePowerDvd hn).mpr fun q hq ↦ (hmod' q hq).trans (hmod q hq).symm
  rw [paMod_eq_self_of_lt hu', paMod_eq_self_of_lt hu] at hmod_eq
  exact hmod_eq

end DefinableCRT

end Papers.arxiv_2307_10465
