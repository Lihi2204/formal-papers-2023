module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. R. Kschischang, F. Manganiello, A.
   Ravagnani, K. Savary, "External Codes for Multiple Unicast Networks via Interference
   Alignment", arXiv:2309.04431 (v1), https://arxiv.org/abs/2309.04431. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharP.Two
public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2309_04431.TimeSharing

/-!
# The Role of the Field Characteristic

This module formalizes Theorem 27 and Remark 28 in Section 5 (`\label{s:char}`,
`FFAK.tex:978-1058`) of F. R. Kschischang, F. Manganiello, A. Ravagnani, and K. Savary,
*External Codes for Multiple Unicast Networks via Interference Alignment* (`arXiv:2309.04431v1`),
analyzing the dependence of the achievable rate region of `example26LMUC Fq`
(`ℒ = (2, (1, 2), (1, 2), F)` from Example 26) on the characteristic of the
underlying finite field `𝔽_q`:

1. **Theorem 27, Part 1 (`FFAK.tex:1000-1001, 1014-1015`)**: When `q` is odd (`ringChar Fq ≠ 2`
   or `Odd (Fintype.card Fq)`), the `1`-code `C = 𝔽_q × ⟨(1, -1)⟩` (`oddCharCode`) is
   unambiguous for `ℒ`, so `(1, 1) ∈ ℛ₁(ℒ) ⊆ ℛ(ℒ)` (`theorem27_odd_rate_one_one_mem_shot`,
   `theorem27_odd_rate_one_one_mem`).
2. **Theorem 27, Part 2 (`FFAK.tex:1002-1006, 1017-1058`)**: When `q` is even (`CharP Fq 2` or
   `Even (Fintype.card Fq)`), for every `m ≥ 1` and every unambiguous `m`-code `C = C₁ × C₂`,
   characteristic-`2` interference alignment forces `Fan₂(C) ⊆ f_{2,1}⁻¹(IS₁(C))`,
   yielding `|C₁|² · |C₂| ≤ (q^m)²` and `2 α₁ + α₂ ≤ 2` on `ℛ_m(ℒ)` and
   `ℛ(ℒ)` (`theorem27_even_outerBound_shot`, `theorem27_even_outerBound`), so `(1, 1) ∉ ℛ(ℒ)`
   (`theorem27_even_rate_one_one_not_mem`).
3. **Remark 28 (`FFAK.tex:987, 1009-1011`)**: Even-characteristic achievable rate regions of
   `example26LMUC` are strictly contained in odd-characteristic achievable rate regions
   (`remark28_achievableRateRegion_subset`, `remark28_achievableRateRegion_ssubset`,
   `remark28_achievableRateRegion_ne`), with `(1, 1)` bounded away by `1 ≤ 3 - (2 α₁ + α₂)`.
-/

public section

namespace Papers.arxiv_2309_04431

open Matrix BigOperators
open scoped Papers.arxiv_2309_04431

/-! ### 1. Channel Equations and Interference Sets for `example26LMUC` -/

section Example26Channel

variable {Fq : Type*} [CommRing Fq] {E : Type*} [AddCommGroup E] [Module Fq E]

private theorem fin_two_eq_one_of_ne_zero {j : Fin 2} (hj : j ≠ 0) : j = 1 := by
  fin_cases j
  · exact False.elim (hj rfl)
  · rfl

private theorem fin_two_eq_zero_of_ne_one {j : Fin 2} (hj : j ≠ 1) : j = 0 := by
  fin_cases j
  · rfl
  · exact False.elim (hj rfl)

/-- In `example26LMUC Fq`, right multiplication by `F_{1,1} = (1)` is the identity on `E^1`. -/
theorem example26_actMatrix_block00 (v : Fin ((example26LMUC Fq).s 0) → E) :
    LMUC.actMatrix v ((example26LMUC Fq).block 0 0) = v := by
  ext b; fin_cases b; change (1 : Fq) • v 0 + 0 = v 0; simp

/-- In `example26LMUC Fq`, right multiplication by `F_{1,2} = (1, 1)` sends `(a)` to `(a, a)`. -/
theorem example26_actMatrix_block01 (v : Fin ((example26LMUC Fq).s 0) → E) :
    LMUC.actMatrix v ((example26LMUC Fq).block 0 1) = ![v 0, v 0] := by
  ext b; fin_cases b <;> (change (1 : Fq) • v 0 + 0 = v 0; simp)

/-- In `example26LMUC Fq`, right multiplication by `F_{2,1} = (1; 1)` sends `(a, b)` to `a + b`. -/
theorem example26_actMatrix_block10 (v : Fin ((example26LMUC Fq).s 1) → E) :
    LMUC.actMatrix v ((example26LMUC Fq).block 1 0) = ![v 0 + v 1] := by
  ext b; fin_cases b; change (1 : Fq) • v 0 + ((1 : Fq) • v 1 + 0) = v 0 + v 1; simp

/-- In `example26LMUC Fq`, right multiplication by `F_{2,2} = I_2` is the identity on `E^2`. -/
theorem example26_actMatrix_block11 (v : Fin ((example26LMUC Fq).s 1) → E) :
    LMUC.actMatrix v ((example26LMUC Fq).block 1 1) = v := by
  ext b; fin_cases b
  · change (1 : Fq) • v 0 + ((0 : Fq) • v 1 + 0) = v 0; simp
  · change (0 : Fq) • v 0 + ((1 : Fq) • v 1 + 0) = v 1; simp

/-- Terminal `T₁`'s received symbol in `example26LMUC Fq` is `c 0 0 + (c 1 0 + c 1 1)`. -/
theorem example26_channelOutput_zero_apply
    (c : ∀ j : Fin (example26LMUC Fq).n, Fin ((example26LMUC Fq).s j) → E) :
    (example26LMUC Fq).channelOutput c 0 0 = c 0 0 + (c 1 0 + c 1 1) := by
  rw [(example26LMUC Fq).channelOutput_eq_sum]
  change (∑ j : Fin 2, LMUC.actMatrix (c j) ((example26LMUC Fq).block j 0)) 0 = _
  rw [Fin.sum_univ_two, Pi.add_apply, example26_actMatrix_block00, example26_actMatrix_block10]; rfl

/-- Terminal `T₂`'s first received symbol in `example26LMUC Fq` is `c 0 0 + c 1 0`. -/
theorem example26_channelOutput_one_zero
    (c : ∀ j : Fin (example26LMUC Fq).n, Fin ((example26LMUC Fq).s j) → E) :
    (example26LMUC Fq).channelOutput c 1 0 = c 0 0 + c 1 0 := by
  rw [(example26LMUC Fq).channelOutput_eq_sum]
  change (∑ j : Fin 2, LMUC.actMatrix (c j) ((example26LMUC Fq).block j 1)) 0 = _
  rw [Fin.sum_univ_two, Pi.add_apply, example26_actMatrix_block01, example26_actMatrix_block11]; rfl

/-- Terminal `T₂`'s second received symbol in `example26LMUC Fq` is `c 0 0 + c 1 1`. -/
theorem example26_channelOutput_one_one
    (c : ∀ j : Fin (example26LMUC Fq).n, Fin ((example26LMUC Fq).s j) → E) :
    (example26LMUC Fq).channelOutput c 1 1 = c 0 0 + c 1 1 := by
  rw [(example26LMUC Fq).channelOutput_eq_sum]
  change (∑ j : Fin 2, LMUC.actMatrix (c j) ((example26LMUC Fq).block j 1)) 1 = _
  rw [Fin.sum_univ_two, Pi.add_apply, example26_actMatrix_block01, example26_actMatrix_block11]; rfl

/-- The channel output of `example26LMUC` depends only on the additive structure of `E`. -/
theorem example26_channelOutput_indep {R : Type*} [CommRing R] [Module R E]
    (c : ∀ j : Fin (example26LMUC Fq).n, Fin ((example26LMUC Fq).s j) → E)
    (i : Fin (example26LMUC Fq).n) :
    (example26LMUC Fq).channelOutput c i = (example26LMUC R).channelOutput c i := by
  fin_cases i
  · ext b; fin_cases b
    change (example26LMUC Fq).channelOutput c 0 0 = (example26LMUC R).channelOutput c 0 0
    rw [example26_channelOutput_zero_apply, example26_channelOutput_zero_apply]
  · ext b; fin_cases b
    · change (example26LMUC Fq).channelOutput c 1 0 = (example26LMUC R).channelOutput c 1 0
      rw [example26_channelOutput_one_zero, example26_channelOutput_one_zero]
    · change (example26LMUC Fq).channelOutput c 1 1 = (example26LMUC R).channelOutput c 1 1
      rw [example26_channelOutput_one_one, example26_channelOutput_one_one]

/-- Unambiguity of a code `C` for `example26LMUC` over `E` is independent of the base ring. -/
theorem example26_isUnambiguous_iff_indep {R : Type*} [CommRing R] [Module R E] [DecidableEq E]
    (C : (example26LMUC Fq).CodeOver E) :
    (example26LMUC Fq).IsUnambiguous C ↔ (example26LMUC R).IsUnambiguous C := by
  have hfan : ∀ i x,
      (example26LMUC Fq).fanOutWord C i x = (example26LMUC R).fanOutWord C i x := by
    intro i x; ext y
    rw [(example26LMUC Fq).mem_fanOutWord_iff, (example26LMUC R).mem_fanOutWord_iff]
    simp only [example26_channelOutput_indep (Fq := Fq) (R := R)]
  rw [(example26LMUC Fq).isUnambiguous_iff, (example26LMUC R).isUnambiguous_iff]
  simp only [hfan]

variable [DecidableEq E]

/-- In `example26LMUC Fq`, `IS₁(C) = f_{2,1}(C₂) = {![v 0 + v 1] | v ∈ C₂}` (`FFAK.tex:1031`). -/
theorem example26_interferenceSet_zero_eq (C : (example26LMUC Fq).CodeOver E) :
    (example26LMUC Fq).interferenceSet C 0 =
      (C 1).image (fun v ↦ LMUC.actMatrix v ((example26LMUC Fq).block 1 0)) := by
  ext y; rw [(example26LMUC Fq).mem_interferenceSet_iff, Finset.mem_image]
  have herase : (Finset.univ.erase (0 : Fin (example26LMUC Fq).n)) = {1} := by
    change (Finset.univ.erase (0 : Fin 2)) = {1}; decide
  simp only [herase, Finset.sum_singleton]
  refine ⟨fun ⟨c, hc, h⟩ ↦ ⟨c 1, hc 1 (by change (1 : Fin 2) ≠ 0; decide), h⟩,
    fun ⟨v, hv, h⟩ ↦ ⟨Function.update 0 1 v, fun j hj ↦ ?_, by simpa using h⟩⟩
  have hj1 : j = 1 := fin_two_eq_one_of_ne_zero hj
  subst hj1; simpa using hv

/-- Membership characterization for `IS₁(C) = f_{2,1}(C₂)` (`FFAK.tex:1031`). -/
theorem example26_mem_interferenceSet_zero_iff (C : (example26LMUC Fq).CodeOver E)
    (y : Fin ((example26LMUC Fq).t 0) → E) :
    y ∈ (example26LMUC Fq).interferenceSet C 0 ↔ ∃ v ∈ C 1, v 0 + v 1 = y 0 := by
  rw [example26_interferenceSet_zero_eq, Finset.mem_image]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ by rw [← h, example26_actMatrix_block10]; rfl,
     fun h ↦ by ext b; fin_cases b; rw [example26_actMatrix_block10]; exact h⟩

/-- In `example26LMUC Fq`, `IS₂(C) = f_{1,2}(C₁) = {![u 0, u 0] | u ∈ C₁}`. -/
theorem example26_interferenceSet_one_eq (C : (example26LMUC Fq).CodeOver E) :
    (example26LMUC Fq).interferenceSet C 1 =
      (C 0).image (fun u ↦ LMUC.actMatrix u ((example26LMUC Fq).block 0 1)) := by
  ext y; rw [(example26LMUC Fq).mem_interferenceSet_iff, Finset.mem_image]
  have herase : (Finset.univ.erase (1 : Fin (example26LMUC Fq).n)) = {0} := by
    change (Finset.univ.erase (1 : Fin 2)) = {0}; decide
  simp only [herase, Finset.sum_singleton]
  refine ⟨fun ⟨c, hc, h⟩ ↦ ⟨c 0, hc 0 (by change (0 : Fin 2) ≠ 1; decide), h⟩,
    fun ⟨u, hu, h⟩ ↦ ⟨Function.update 0 0 u, fun j hj ↦ ?_, by simpa using h⟩⟩
  have hj0 : j = 0 := fin_two_eq_zero_of_ne_one hj
  subst hj0; simpa using hu

/-- Membership characterization for `IS₂(C) = f_{1,2}(C₁)` (`FFAK.tex:1072`). -/
theorem example26_mem_interferenceSet_one_iff (C : (example26LMUC Fq).CodeOver E)
    (y : Fin ((example26LMUC Fq).t 1) → E) :
    y ∈ (example26LMUC Fq).interferenceSet C 1 ↔ ∃ u ∈ C 0, ![u 0, u 0] = y := by
  rw [example26_interferenceSet_one_eq, Finset.mem_image]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
  rw [example26_actMatrix_block01]
  exact Iff.rfl

/-- In `example26LMUC Fq`, injectivity of `f_{1,2}` gives `|IS₂(C)| = |C₁|` (`FFAK.tex:1053`). -/
theorem example26_card_interferenceSet_one (C : (example26LMUC Fq).CodeOver E) :
    ((example26LMUC Fq).interferenceSet C 1).card = (C 0).card := by
  rw [example26_interferenceSet_one_eq]
  refine Finset.card_image_of_injective _ fun u₁ u₂ h ↦ ?_
  dsimp only at h; rw [example26_actMatrix_block01, example26_actMatrix_block01] at h
  ext a; fin_cases a; exact congrFun h 0

/-- Characterization of `Fan₂(v, C)` (`\label{e:even-fan}`, `FFAK.tex:1042`). -/
theorem example26_mem_fanOutWord_one_iff (C : (example26LMUC Fq).CodeOver E)
    (v : Fin ((example26LMUC Fq).s 1) → E) (w : Fin ((example26LMUC Fq).t 1) → E) :
    w ∈ (example26LMUC Fq).fanOutWord C 1 v ↔
      ∃ u ∈ C 0, (![v 0 + u 0, v 1 + u 0] : Fin ((example26LMUC Fq).t 1) → E) = w := by
  rw [(example26LMUC Fq).fanOutWord_eq_translate_interferenceSet,
    example26_actMatrix_block11, example26_interferenceSet_one_eq, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
    rw [example26_actMatrix_block01]; exact ⟨u, hu, by ext b; fin_cases b <;> rfl⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨LMUC.actMatrix u ((example26LMUC Fq).block 0 1), Finset.mem_image.mpr ⟨u, hu, rfl⟩, ?_⟩
    rw [example26_actMatrix_block01]; ext b; fin_cases b <;> rfl

end Example26Channel

/-! ### 2. Field Characteristic Parity Helpers -/

section CharacteristicHelpers

/-- Any finite field `Fq` of odd cardinality `q` has characteristic `ringChar Fq ≠ 2`. -/
theorem ringChar_ne_two_of_odd_card {Fq : Type*} [Field Fq] [Fintype Fq]
    (hodd : Odd (Fintype.card Fq)) : ringChar Fq ≠ 2 := by
  intro hchar
  have : CharP Fq 2 := by rw [← ringChar.eq_iff]; exact hchar
  rcases FiniteField.card Fq 2 with ⟨n, _, hcard⟩
  have heven : Even (Fintype.card Fq) := by
    rw [hcard, even_iff_two_dvd]; exact dvd_pow_self 2 n.ne_zero
  exact (Nat.not_even_iff_odd.mpr hodd) heven

/-- Any finite field `Fq` of even cardinality `q` has characteristic `2` (`CharP Fq 2`). -/
theorem charP_two_of_even_card {Fq : Type*} [Field Fq] [Fintype Fq]
    (heven : Even (Fintype.card Fq)) : CharP Fq 2 := by
  rcases FiniteField.card' Fq with ⟨p, hchar, n, hp, hcard⟩
  have hdvd : 2 ∣ p ^ (n : ℕ) := by rw [← hcard]; exact even_iff_two_dvd.mp heven
  have hp2 : p = 2 :=
    (Nat.Prime.dvd_iff_eq hp (Nat.Prime.ne_one Nat.prime_two)).mp
      (Nat.Prime.dvd_of_dvd_pow Nat.prime_two hdvd)
  rwa [← hp2]

/-- In any module `E` over a characteristic-`2` ring `Fq`, every element satisfies `x + x = 0`. -/
theorem add_self_eq_zero_of_charP_two {Fq : Type*} [Ring Fq] [CharP Fq 2]
    {E : Type*} [AddCommGroup E] [Module Fq E] (x : E) : x + x = 0 := by
  have h2 : (2 : Fq) = 0 := CharP.cast_eq_zero Fq 2
  calc x + x = ((1 : Fq) + 1) • x := by rw [add_smul, one_smul]
    _ = (2 : Fq) • x := by norm_num
    _ = 0 := by rw [h2, zero_smul]

/-- In any module `E` over a characteristic-`2` ring `Fq`, `(x + z) + (y + z) = x + y`. -/
theorem add_cancel_right_of_charP_two {Fq : Type*} [Ring Fq] [CharP Fq 2]
    {E : Type*} [AddCommGroup E] [Module Fq E] (x y z : E) : (x + z) + (y + z) = x + y := by
  calc (x + z) + (y + z) = (x + y) + (z + z) := by abel
    _ = x + y := by rw [add_self_eq_zero_of_charP_two (Fq := Fq) z, add_zero]

/-- In any module `E` over a characteristic-`2` ring `Fq`, `(x + y) + x = y`. -/
theorem add_add_cancel_left_of_charP_two {Fq : Type*} [Ring Fq] [CharP Fq 2]
    {E : Type*} [AddCommGroup E] [Module Fq E] (x y : E) : (x + y) + x = y := by
  calc (x + y) + x = y + (x + x) := by abel
    _ = y := by rw [add_self_eq_zero_of_charP_two (Fq := Fq) x, add_zero]

end CharacteristicHelpers

/-! ### 3. Theorem 27, Part 1: Odd Characteristic (`(1, 1) ∈ ℛ₁(ℒ) ⊆ ℛ(ℒ)`) -/

section Theorem27Odd

variable (Fq : Type*) [Field Fq] [Fintype Fq]

/-- **Theorem 27, Part 1 (`FFAK.tex:1014-1015`)**: The `1`-code `C = 𝔽_q × ⟨(1, -1)⟩` for
`example26LMUC Fq`, where `C₁ = 𝔽_q^1` and `C₂ = {(a, -a) | a ∈ 𝔽_q}`. -/
def oddCharCode [DecidableEq Fq] : (example26LMUC Fq).CodeOver Fq
  | 0 => Finset.univ
  | 1 => Finset.univ.image (fun a : Fq ↦ ![a, -a])

/-- `|C₁| = q` for `oddCharCode Fq`. -/
@[simp]
theorem card_oddCharCode_zero [DecidableEq Fq] :
    (oddCharCode Fq 0).card = Fintype.card Fq := by
  change (Finset.univ : Finset (Fin 1 → Fq)).card = Fintype.card Fq; simp

/-- `|C₂| = q` for `oddCharCode Fq`. -/
@[simp]
theorem card_oddCharCode_one [DecidableEq Fq] :
    (oddCharCode Fq 1).card = Fintype.card Fq := by
  change (Finset.univ.image (fun a : Fq ↦ ![a, -a])).card = Fintype.card Fq
  rw [Finset.card_image_of_injective _ (fun a₁ a₂ h ↦ congrFun h 0), Finset.card_univ]

/-- Each component codebook of `oddCharCode Fq` is nonempty. -/
theorem oddCharCode_nonempty [DecidableEq Fq] (i : Fin (example26LMUC Fq).n) :
    (oddCharCode Fq i).Nonempty := by
  rw [← Finset.card_pos]; fin_cases i
  · change 0 < (oddCharCode Fq 0).card; rw [card_oddCharCode_zero]; exact Fintype.card_pos
  · change 0 < (oddCharCode Fq 1).card; rw [card_oddCharCode_one]; exact Fintype.card_pos

theorem mem_oddCharCode_one_iff [DecidableEq Fq] (v : Fin ((example26LMUC Fq).s 1) → Fq) :
    v ∈ oddCharCode Fq 1 ↔ ∃ a : Fq, (![a, -a] : Fin ((example26LMUC Fq).s 1) → Fq) = v := by
  let f : Fq → (Fin ((example26LMUC Fq).s 1) → Fq) := fun a ↦ ![a, -a]
  have h : oddCharCode Fq 1 = (Finset.univ : Finset Fq).image f := rfl
  rw [h, Finset.mem_image]
  exact ⟨fun ⟨a, _, ha⟩ ↦ ⟨a, ha⟩, fun ⟨a, ha⟩ ↦ ⟨a, Finset.mem_univ a, ha⟩⟩

/-- **Theorem 27, Part 1 (`FFAK.tex:1014-1015`)**: When `ringChar Fq ≠ 2`, the `1`-code
`C = 𝔽_q × ⟨(1, -1)⟩` (`oddCharCode Fq`) is unambiguous for `example26LMUC Fq`. -/
theorem oddCharCode_isUnambiguous [DecidableEq Fq] (hchar : ringChar Fq ≠ 2) :
    (example26LMUC Fq).IsUnambiguous (oddCharCode Fq) := by
  rw [(example26LMUC Fq).isUnambiguous_iff]
  intro i x₁ x₂ hx₁ hx₂ hne; rw [Finset.disjoint_left]; intro y hy₁ hy₂
  rw [LMUC.mem_fanOutWord_iff] at hy₁ hy₂
  rcases hy₁ with ⟨c₁, rfl, hc₁, rfl⟩; rcases hy₂ with ⟨c₂, rfl, hc₂, hy⟩
  apply hne; fin_cases i
  · have h1_ne : (1 : Fin (example26LMUC Fq).n) ≠ 0 := Fin.ne_of_val_ne Nat.one_ne_zero
    rcases (mem_oddCharCode_one_iff Fq (c₁ 1)).mp (hc₁ 1 h1_ne) with ⟨a₁, ha₁⟩
    rcases (mem_oddCharCode_one_iff Fq (c₂ 1)).mp (hc₂ 1 h1_ne) with ⟨a₂, ha₂⟩
    have h0 : (example26LMUC Fq).channelOutput c₂ 0 0 =
        (example26LMUC Fq).channelOutput c₁ 0 0 := congrFun hy 0
    rw [example26_channelOutput_zero_apply, example26_channelOutput_zero_apply] at h0
    have hsum₁ : c₁ 1 0 + c₁ 1 1 = 0 := by rw [← ha₁]; exact add_neg_cancel a₁
    have hsum₂ : c₂ 1 0 + c₂ 1 1 = 0 := by rw [← ha₂]; exact add_neg_cancel a₂
    rw [hsum₁, hsum₂, add_zero, add_zero] at h0
    ext b; fin_cases b; exact h0.symm
  · rcases (mem_oddCharCode_one_iff Fq (c₁ 1)).mp hx₁ with ⟨a₁, ha₁⟩
    rcases (mem_oddCharCode_one_iff Fq (c₂ 1)).mp hx₂ with ⟨a₂, ha₂⟩
    have h0 : (example26LMUC Fq).channelOutput c₂ 1 0 =
        (example26LMUC Fq).channelOutput c₁ 1 0 := congrFun hy 0
    have h1 : (example26LMUC Fq).channelOutput c₂ 1 1 =
        (example26LMUC Fq).channelOutput c₁ 1 1 := congrFun hy 1
    rw [example26_channelOutput_one_zero, example26_channelOutput_one_zero] at h0
    rw [example26_channelOutput_one_one, example26_channelOutput_one_one] at h1
    have hc₁0 : c₁ 1 0 = a₁ := by rw [← ha₁]; rfl
    have hc₁1 : c₁ 1 1 = -a₁ := by rw [← ha₁]; rfl
    have hc₂0 : c₂ 1 0 = a₂ := by rw [← ha₂]; rfl
    have hc₂1 : c₂ 1 1 = -a₂ := by rw [← ha₂]; rfl
    rw [hc₁0, hc₂0] at h0; rw [hc₁1, hc₂1] at h1
    have htwo : (2 : Fq) * (a₁ - a₂) = 0 := by linear_combination -h0 + h1
    have ha : a₁ = a₂ :=
      sub_eq_zero.mp ((mul_eq_zero.mp htwo).resolve_left (Ring.two_ne_zero hchar))
    change c₁ 1 = c₂ 1; rw [← ha₁, ← ha₂, ha]

/-- **Theorem 27, Part 1 (`FFAK.tex:1000-1001`)**: When `ringChar Fq ≠ 2`,
`(1, 1) ∈ ℛ₁(example26LMUC Fq)`. -/
theorem theorem27_odd_rate_one_one_mem_shot (hchar : ringChar Fq ≠ 2) :
    (![(1 : ℝ), 1] : Fin (example26LMUC Fq).n → ℝ) ∈
      (example26LMUC Fq).achievableRateRegionShot 1 := by
  classical
  rw [(example26LMUC Fq).mem_achievableRateRegionShot_one_iff]
  refine ⟨oddCharCode Fq, oddCharCode_isUnambiguous Fq hchar, oddCharCode_nonempty Fq, ?_⟩
  have hb : (1 : ℝ) < (Fintype.card Fq : ℝ) := by exact_mod_cast Fintype.one_lt_card
  intro i; fin_cases i
  · change (1 : ℝ) = Real.logb (Fintype.card Fq : ℝ) ((oddCharCode Fq 0).card : ℝ)
    rw [card_oddCharCode_zero, Real.logb_self_eq_one hb]
  · change (1 : ℝ) = Real.logb (Fintype.card Fq : ℝ) ((oddCharCode Fq 1).card : ℝ)
    rw [card_oddCharCode_one, Real.logb_self_eq_one hb]

/-- **Theorem 27, Part 1 (`FFAK.tex:1000-1001`)**: When `Odd (Fintype.card Fq)`,
`(1, 1) ∈ ℛ₁(example26LMUC Fq)`. -/
theorem theorem27_odd_rate_one_one_mem_shot_of_odd_card (hodd : Odd (Fintype.card Fq)) :
    (![(1 : ℝ), 1] : Fin (example26LMUC Fq).n → ℝ) ∈
      (example26LMUC Fq).achievableRateRegionShot 1 :=
  theorem27_odd_rate_one_one_mem_shot Fq (ringChar_ne_two_of_odd_card hodd)

/-- **Theorem 27, Part 1 (`FFAK.tex:1000-1001`)**: When `ringChar Fq ≠ 2`,
`(1, 1) ∈ ℛ(example26LMUC Fq)`. -/
theorem theorem27_odd_rate_one_one_mem (hchar : ringChar Fq ≠ 2) :
    (![(1 : ℝ), 1] : Fin (example26LMUC Fq).n → ℝ) ∈ (example26LMUC Fq).achievableRateRegion :=
  (example26LMUC Fq).achievableRateRegionShot_subset_achievableRateRegion le_rfl
    (theorem27_odd_rate_one_one_mem_shot Fq hchar)

/-- **Theorem 27, Part 1 (`FFAK.tex:1000-1001`)**: When `Odd (Fintype.card Fq)`,
`(1, 1) ∈ ℛ(example26LMUC Fq)`. -/
theorem theorem27_odd_rate_one_one_mem_of_odd_card (hodd : Odd (Fintype.card Fq)) :
    (![(1 : ℝ), 1] : Fin (example26LMUC Fq).n → ℝ) ∈ (example26LMUC Fq).achievableRateRegion :=
  theorem27_odd_rate_one_one_mem Fq (ringChar_ne_two_of_odd_card hodd)

end Theorem27Odd

/-! ### 4. Theorem 27, Part 2: Even Characteristic (`2 α₁ + α₂ ≤ 2` and `(1, 1) ∉ ℛ(ℒ)`) -/

section Theorem27Even

variable (Fq : Type*) [Field Fq] [Fintype Fq]

/-- **Equation (4) (`\label{e:is1}`, `FFAK.tex:1027-1028`)**: For `m ≥ 1` and any unambiguous
`m`-code `C` for `example26LMUC Fq`, `|C₁| · |IS₁(C)| ≤ q^m`. -/
theorem theorem27_even_eq4_card_mul_interferenceSet_zero_le {m : ℕ} (hm : 1 ≤ m)
    {C : (example26LMUC Fq).ExternalCode m} (hC : (example26LMUC Fq).IsUnambiguous C) :
    (C 0).card * ((example26LMUC Fq).interferenceSet C 0).card ≤ Fintype.card Fq ^ m := by
  rw [← hC.card_fanOut_eq_mul (example26LMUC Fq) 0]
  calc ((example26LMUC Fq).fanOut C 0).card
      ≤ Fintype.card (Fin ((example26LMUC Fq).t 0) → extField Fq m) := Finset.card_le_univ _
    _ = Fintype.card (extField Fq m) := by change Fintype.card (Fin 1 → extField Fq m) = _; simp
    _ = Fintype.card Fq ^ m := card_extField Fq hm

variable [CharP Fq 2]

/-- **Preimage decomposition in characteristic `2` (`\label{e:even-preimage}`,
`FFAK.tex:1030-1039`)**: Every `v ∈ C₂` satisfies `![v 0 + v 1] ∈ IS₁(C)` and
`v = ![v 0, (v 0 + v 1) + v 0]`. -/
theorem theorem27_even_preimage_mem_interferenceSet_zero {m : ℕ}
    (C : (example26LMUC Fq).ExternalCode m)
    {v : Fin ((example26LMUC Fq).s 1) → extField Fq m} (hv : v ∈ C 1) :
    (![v 0 + v 1] : Fin ((example26LMUC Fq).t 0) → extField Fq m) ∈
      (example26LMUC Fq).interferenceSet C 0 ∧ v = ![v 0, (v 0 + v 1) + v 0] := by
  refine ⟨(example26_mem_interferenceSet_zero_iff C _).mpr ⟨v, hv, rfl⟩, ?_⟩
  funext b; fin_cases b
  · rfl
  · change v 1 = (v 0 + v 1) + v 0
    exact (add_add_cancel_left_of_charP_two (Fq := Fq) (v 0) (v 1)).symm

/-- **Characteristic-`2` interference alignment (`\label{e:even-fan}`, `FFAK.tex:1040-1047`)**:
For any `v ∈ C₂` and `w ∈ Fan₂(v, C)`, `w 0 + w 1 = v 0 + v 1`. -/
theorem theorem27_even_fanOutWord_one_sum_eq {m : ℕ} (C : (example26LMUC Fq).ExternalCode m)
    {v : Fin ((example26LMUC Fq).s 1) → extField Fq m}
    {w : Fin ((example26LMUC Fq).t 1) → extField Fq m}
    (hw : w ∈ (example26LMUC Fq).fanOutWord C 1 v) : w 0 + w 1 = v 0 + v 1 := by
  rcases (example26_mem_fanOutWord_one_iff C v w).mp hw with ⟨u, _, rfl⟩
  exact add_cancel_right_of_charP_two (Fq := Fq) (v 0) (v 1) (u 0)

/-- **Equation (6) (`\label{eql}`, `FFAK.tex:1049-1051`)**: In characteristic `2`,
`Fan₂(C) ⊆ f_{2,1}⁻¹(IS₁(C))`, i.e. every `w ∈ Fan₂(C)` has `![w 0 + w 1] ∈ IS₁(C)`. -/
theorem theorem27_even_fanOut_one_sum_mem_interferenceSet_zero {m : ℕ}
    (C : (example26LMUC Fq).ExternalCode m) {w : Fin ((example26LMUC Fq).t 1) → extField Fq m}
    (hw : w ∈ (example26LMUC Fq).fanOut C 1) :
    (![w 0 + w 1] : Fin ((example26LMUC Fq).t 0) → extField Fq m) ∈
      (example26LMUC Fq).interferenceSet C 0 := by
  rcases (LMUC.mem_fanOut_iff (example26LMUC Fq) C 1 w).mp hw with ⟨v, hv, hwv⟩
  exact (example26_mem_interferenceSet_zero_iff C _).mpr
    ⟨v, hv, (theorem27_even_fanOutWord_one_sum_eq Fq C hwv).symm⟩

/-- **Injective parameterization of `f_{2,1}⁻¹(IS₁(C))` (`FFAK.tex:1046-1054`)**: The map
`w ↦ (![w 0 + w 1], w 0)` on `𝔽_{q^m}^2` is injective in characteristic `2`. -/
theorem theorem27_even_preimagePair_injective {m : ℕ} :
    Function.Injective
      (fun w : Fin ((example26LMUC Fq).t 1) → extField Fq m ↦
        ((![w 0 + w 1] : Fin ((example26LMUC Fq).t 0) → extField Fq m), w 0)) := by
  intro w₁ w₂ h
  have hsum : w₁ 0 + w₁ 1 = w₂ 0 + w₂ 1 := congrFun (Prod.ext_iff.mp h).1 0
  have h0 : w₁ 0 = w₂ 0 := (Prod.ext_iff.mp h).2
  funext b; fin_cases b
  · exact h0
  · change w₁ 1 = w₂ 1
    calc w₁ 1 = (w₁ 0 + w₁ 1) + w₁ 0 :=
        (add_add_cancel_left_of_charP_two (Fq := Fq) (w₁ 0) (w₁ 1)).symm
      _ = (w₂ 0 + w₂ 1) + w₂ 0 := by rw [hsum, h0]
      _ = w₂ 1 := add_add_cancel_left_of_charP_two (Fq := Fq) (w₂ 0) (w₂ 1)

/-- **Cardinality bound on `Fan₂(C)` (`FFAK.tex:1050-1054`)**: In characteristic `2`, for `m ≥ 1`,
`|Fan₂(C)| ≤ |IS₁(C)| · q^m`. -/
theorem theorem27_even_card_fanOut_one_le {m : ℕ} (hm : 1 ≤ m)
    (C : (example26LMUC Fq).ExternalCode m) :
    ((example26LMUC Fq).fanOut C 1).card ≤
      ((example26LMUC Fq).interferenceSet C 0).card * Fintype.card Fq ^ m := by
  let f : (Fin ((example26LMUC Fq).t 1) → extField Fq m) →
      (Fin ((example26LMUC Fq).t 0) → extField Fq m) × extField Fq m :=
    fun w ↦ ((![w 0 + w 1] : Fin ((example26LMUC Fq).t 0) → extField Fq m), w 0)
  have hsub : ((example26LMUC Fq).fanOut C 1).image f ⊆
      ((example26LMUC Fq).interferenceSet C 0) ×ˢ (Finset.univ : Finset (extField Fq m)) := by
    intro p hp; rcases Finset.mem_image.mp hp with ⟨w, hw, rfl⟩
    exact Finset.mem_product.mpr
      ⟨theorem27_even_fanOut_one_sum_mem_interferenceSet_zero Fq C hw, Finset.mem_univ _⟩
  calc ((example26LMUC Fq).fanOut C 1).card
      = (((example26LMUC Fq).fanOut C 1).image f).card :=
        (Finset.card_image_of_injective _ (theorem27_even_preimagePair_injective Fq)).symm
    _ ≤ (((example26LMUC Fq).interferenceSet C 0) ×ˢ (Finset.univ : Finset (extField Fq m))).card :=
        Finset.card_le_card hsub
    _ = ((example26LMUC Fq).interferenceSet C 0).card * Fintype.card Fq ^ m := by
        rw [Finset.card_product, Finset.card_univ, card_extField Fq hm]

/-- **Codebook cardinality bound in characteristic `2` (`FFAK.tex:1054-1055`)**: For `m ≥ 1` and
any unambiguous `m`-code `C` for `example26LMUC Fq`, `|C₁|² · |C₂| ≤ (q^m)²`. -/
theorem theorem27_even_card_sq_mul_card_le {m : ℕ} (hm : 1 ≤ m)
    {C : (example26LMUC Fq).ExternalCode m} (hC : (example26LMUC Fq).IsUnambiguous C) :
    (C 0).card ^ 2 * (C 1).card ≤ (Fintype.card Fq ^ m) ^ 2 := by
  have hfan1 : ((example26LMUC Fq).fanOut C 1).card = (C 1).card * (C 0).card := by
    rw [hC.card_fanOut_eq_mul (example26LMUC Fq) 1, example26_card_interferenceSet_one]
  calc (C 0).card ^ 2 * (C 1).card
      = (C 0).card * ((C 1).card * (C 0).card) := by ring
    _ = (C 0).card * ((example26LMUC Fq).fanOut C 1).card := by rw [hfan1]
    _ ≤ (C 0).card * (((example26LMUC Fq).interferenceSet C 0).card * Fintype.card Fq ^ m) :=
        Nat.mul_le_mul_left _ (theorem27_even_card_fanOut_one_le Fq hm C)
    _ = ((C 0).card * ((example26LMUC Fq).interferenceSet C 0).card) * Fintype.card Fq ^ m := by
        ring
    _ ≤ Fintype.card Fq ^ m * Fintype.card Fq ^ m :=
        Nat.mul_le_mul_right _ (theorem27_even_eq4_card_mul_interferenceSet_zero_le Fq hm hC)
    _ = (Fintype.card Fq ^ m) ^ 2 := (sq _).symm

/-- **Theorem 27, Part 2, Equation (3) (`\label{e:final}`, `FFAK.tex:1002-1005, 1056-1057`)**:
In characteristic `2`, for any `m ≥ 1` and `(α₁, α₂) ∈ ℛ_m(example26LMUC Fq)`, `2 α₁ + α₂ ≤ 2`. -/
theorem theorem27_even_outerBound_shot {m : ℕ} (hm : 1 ≤ m)
    {α : Fin (example26LMUC Fq).n → ℝ}
    (hα : α ∈ (example26LMUC Fq).achievableRateRegionShot m) : 2 * α 0 + α 1 ≤ 2 := by
  rw [LMUC.mem_achievableRateRegionShot_iff] at hα
  rcases hα with ⟨C, hC, hne, hα_eq⟩
  set b : ℝ := (Fintype.card Fq : ℝ) ^ m
  have hb : 1 < b := LMUC.one_lt_card_pow (Fq := Fq) hm
  have hb_pos : 0 < b := zero_lt_one.trans hb
  have hc0_pos : 0 < ((C 0).card : ℝ) := Nat.cast_pos.mpr (Finset.Nonempty.card_pos (hne 0))
  have hc1_pos : 0 < ((C 1).card : ℝ) := Nat.cast_pos.mpr (Finset.Nonempty.card_pos (hne 1))
  have hprod_pos : 0 < ((C 0).card : ℝ) * ((C 0).card : ℝ) * ((C 1).card : ℝ) :=
    mul_pos (mul_pos hc0_pos hc0_pos) hc1_pos
  have hcard_le : ((C 0).card : ℝ) * ((C 0).card : ℝ) * ((C 1).card : ℝ) ≤ b * b := by
    have hreal : (((C 0).card ^ 2 * (C 1).card : ℕ) : ℝ) ≤ (((Fintype.card Fq ^ m) ^ 2 : ℕ) : ℝ) :=
      by exact_mod_cast theorem27_even_card_sq_mul_card_le Fq hm hC
    simpa [b, sq] using hreal
  have hlog_le := (Real.strictMonoOn_logb hb).monotoneOn
    (Set.mem_Ioi.mpr hprod_pos) (Set.mem_Ioi.mpr (mul_pos hb_pos hb_pos)) hcard_le
  have hlog_lhs :
      Real.logb b (((C 0).card : ℝ) * ((C 0).card : ℝ) * ((C 1).card : ℝ)) = 2 * α 0 + α 1 := by
    rw [Real.logb_mul (mul_ne_zero hc0_pos.ne' hc0_pos.ne') hc1_pos.ne',
      Real.logb_mul hc0_pos.ne' hc0_pos.ne', ← hα_eq 0, ← hα_eq 1]; ring
  have hlog_rhs : Real.logb b (b * b) = 2 := by
    rw [Real.logb_mul hb_pos.ne' hb_pos.ne', Real.logb_self_eq_one hb]; ring
  linarith

/-- **Theorem 27, Part 2 (`\label{e:final}`, `FFAK.tex:1002-1006`)**: In characteristic `2`,
every `(α₁, α₂) ∈ ℛ(example26LMUC Fq)` satisfies `2 α₁ + α₂ ≤ 2`. -/
theorem theorem27_even_outerBound {α : Fin (example26LMUC Fq).n → ℝ}
    (hα : α ∈ (example26LMUC Fq).achievableRateRegion) : 2 * α 0 + α 1 ≤ 2 := by
  rw [LMUC.achievableRateRegion_def] at hα
  have hclosed : IsClosed {β : Fin (example26LMUC Fq).n → ℝ | 2 * β 0 + β 1 ≤ 2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  refine closure_minimal (fun β hβ ↦ ?_) hclosed hα
  rcases Set.mem_iUnion₂.mp hβ with ⟨m, hm, hβm⟩
  exact theorem27_even_outerBound_shot Fq hm hβm

/-- **Theorem 27, Part 2 (`FFAK.tex:1006`)**: In characteristic `2`,
`(1, 1) ∉ ℛ(example26LMUC Fq)`. -/
theorem theorem27_even_rate_one_one_not_mem :
    (![(1 : ℝ), 1] : Fin (example26LMUC Fq).n → ℝ) ∉ (example26LMUC Fq).achievableRateRegion := by
  intro hmem; have hbound := theorem27_even_outerBound Fq hmem
  change 2 * (1 : ℝ) + 1 ≤ 2 at hbound; linarith

end Theorem27Even

section Theorem27EvenCard

variable (Fq : Type*) [Field Fq] [Fintype Fq]

/-- **Theorem 27, Part 2 (`\label{e:final}`, `FFAK.tex:1002-1005`)**: When `Even (Fintype.card Fq)`,
every `m ≥ 1` and `(α₁, α₂) ∈ ℛ_m(example26LMUC Fq)` satisfies `2 α₁ + α₂ ≤ 2`. -/
theorem theorem27_even_outerBound_shot_of_even_card (heven : Even (Fintype.card Fq))
    {m : ℕ} (hm : 1 ≤ m) {α : Fin (example26LMUC Fq).n → ℝ}
    (hα : α ∈ (example26LMUC Fq).achievableRateRegionShot m) : 2 * α 0 + α 1 ≤ 2 := by
  have : CharP Fq 2 := charP_two_of_even_card heven
  exact theorem27_even_outerBound_shot Fq hm hα

/-- **Theorem 27, Part 2 (`FFAK.tex:1002-1006`)**: When `Even (Fintype.card Fq)`, every
`(α₁, α₂) ∈ ℛ(example26LMUC Fq)` satisfies `2 α₁ + α₂ ≤ 2`. -/
theorem theorem27_even_outerBound_of_even_card (heven : Even (Fintype.card Fq))
    {α : Fin (example26LMUC Fq).n → ℝ} (hα : α ∈ (example26LMUC Fq).achievableRateRegion) :
    2 * α 0 + α 1 ≤ 2 := by
  have : CharP Fq 2 := charP_two_of_even_card heven
  exact theorem27_even_outerBound Fq hα

/-- **Theorem 27, Part 2 (`FFAK.tex:1006`)**: When `Even (Fintype.card Fq)`,
`(1, 1) ∉ ℛ(example26LMUC Fq)`. -/
theorem theorem27_even_rate_one_one_not_mem_of_even_card (heven : Even (Fintype.card Fq)) :
    (![(1 : ℝ), 1] : Fin (example26LMUC Fq).n → ℝ) ∉ (example26LMUC Fq).achievableRateRegion := by
  have : CharP Fq 2 := charP_two_of_even_card heven
  exact theorem27_even_rate_one_one_not_mem Fq

end Theorem27EvenCard

/-! ### 5. Remark 28: Separation of Even- and Odd-Characteristic Rate Regions -/

/-- For any finite field `Fq`, the corner rate `(1, 0)` belongs to `ℛ₁(example26LMUC Fq)`. -/
theorem example26_rate_one_zero_mem_shot (Fq : Type*) [Field Fq] [Fintype Fq] :
    (![(1 : ℝ), 0] : Fin (example26LMUC Fq).n → ℝ) ∈
      (example26LMUC Fq).achievableRateRegionShot 1 := by
  classical
  rw [(example26LMUC Fq).mem_achievableRateRegionShot_one_iff]
  let C : (example26LMUC Fq).CodeOver Fq := fun i ↦ if i = 0 then Finset.univ else {0}
  refine ⟨C, ?_, ?_, ?_⟩
  · rw [(example26LMUC Fq).isUnambiguous_iff]
    intro i x₁ x₂ hx₁ hx₂ hne; rw [Finset.disjoint_left]; intro y hy₁ hy₂
    rw [LMUC.mem_fanOutWord_iff] at hy₁ hy₂
    rcases hy₁ with ⟨c₁, rfl, hc₁, rfl⟩; rcases hy₂ with ⟨c₂, rfl, hc₂, hy⟩
    apply hne; fin_cases i
    · have h1_ne : (1 : Fin (example26LMUC Fq).n) ≠ 0 := Fin.ne_of_val_ne Nat.one_ne_zero
      have hc₁1 : c₁ 1 = 0 := Finset.mem_singleton.mp (by dsimp only [C] at hc₁; exact hc₁ 1 h1_ne)
      have hc₂1 : c₂ 1 = 0 := Finset.mem_singleton.mp (by dsimp only [C] at hc₂; exact hc₂ 1 h1_ne)
      have h0 : (example26LMUC Fq).channelOutput c₂ 0 0 =
          (example26LMUC Fq).channelOutput c₁ 0 0 := congrFun hy 0
      rw [example26_channelOutput_zero_apply, example26_channelOutput_zero_apply,
        hc₁1, hc₂1] at h0
      simp only [Pi.zero_apply, add_zero] at h0
      ext b; fin_cases b; exact h0.symm
    · have hx₁' : c₁ 1 = 0 := Finset.mem_singleton.mp (by dsimp only [C] at hx₁; exact hx₁)
      have hx₂' : c₂ 1 = 0 := Finset.mem_singleton.mp (by dsimp only [C] at hx₂; exact hx₂)
      exact hx₁'.trans hx₂'.symm
  · intro i; fin_cases i
    · change (Finset.univ : Finset (Fin 1 → Fq)).Nonempty; exact Finset.univ_nonempty
    · change ({0} : Finset (Fin 2 → Fq)).Nonempty; exact Finset.singleton_nonempty 0
  · intro i
    have hb : (1 : ℝ) < (Fintype.card Fq : ℝ) := by exact_mod_cast Fintype.one_lt_card
    fin_cases i
    · change (1 : ℝ) =
        Real.logb (Fintype.card Fq : ℝ) ((Finset.univ : Finset (Fin 1 → Fq)).card : ℝ)
      simp [Real.logb_self_eq_one hb]
    · change (0 : ℝ) = Real.logb (Fintype.card Fq : ℝ) (({0} : Finset (Fin 2 → Fq)).card : ℝ)
      simp

/-- For any finite field `Fq`, the corner rate `(0, 2)` belongs to `ℛ₁(example26LMUC Fq)`. -/
theorem example26_rate_zero_two_mem_shot (Fq : Type*) [Field Fq] [Fintype Fq] :
    (![(0 : ℝ), 2] : Fin (example26LMUC Fq).n → ℝ) ∈
      (example26LMUC Fq).achievableRateRegionShot 1 := by
  classical
  rw [(example26LMUC Fq).mem_achievableRateRegionShot_one_iff]
  let C : (example26LMUC Fq).CodeOver Fq := fun i ↦ if i = 0 then {0} else Finset.univ
  refine ⟨C, ?_, ?_, ?_⟩
  · rw [(example26LMUC Fq).isUnambiguous_iff]
    intro i x₁ x₂ hx₁ hx₂ hne; rw [Finset.disjoint_left]; intro y hy₁ hy₂
    rw [LMUC.mem_fanOutWord_iff] at hy₁ hy₂
    rcases hy₁ with ⟨c₁, rfl, hc₁, rfl⟩; rcases hy₂ with ⟨c₂, rfl, hc₂, hy⟩
    apply hne; fin_cases i
    · have hx₁' : c₁ 0 = 0 := Finset.mem_singleton.mp (by dsimp only [C] at hx₁; exact hx₁)
      have hx₂' : c₂ 0 = 0 := Finset.mem_singleton.mp (by dsimp only [C] at hx₂; exact hx₂)
      exact hx₁'.trans hx₂'.symm
    · have h0_ne : (0 : Fin (example26LMUC Fq).n) ≠ 1 := Fin.ne_of_val_ne Nat.zero_ne_one
      have hc₁0 : c₁ 0 = 0 := Finset.mem_singleton.mp (by dsimp only [C] at hc₁; exact hc₁ 0 h0_ne)
      have hc₂0 : c₂ 0 = 0 := Finset.mem_singleton.mp (by dsimp only [C] at hc₂; exact hc₂ 0 h0_ne)
      have h10 : (example26LMUC Fq).channelOutput c₂ 1 0 =
          (example26LMUC Fq).channelOutput c₁ 1 0 := congrFun hy 0
      have h11 : (example26LMUC Fq).channelOutput c₂ 1 1 =
          (example26LMUC Fq).channelOutput c₁ 1 1 := congrFun hy 1
      rw [example26_channelOutput_one_zero, example26_channelOutput_one_zero,
        hc₁0, hc₂0] at h10
      rw [example26_channelOutput_one_one, example26_channelOutput_one_one,
        hc₁0, hc₂0] at h11
      simp only [Pi.zero_apply, zero_add] at h10 h11
      ext b; fin_cases b
      · exact h10.symm
      · exact h11.symm
  · intro i; fin_cases i
    · change ({0} : Finset (Fin 1 → Fq)).Nonempty; exact Finset.singleton_nonempty 0
    · change (Finset.univ : Finset (Fin 2 → Fq)).Nonempty; exact Finset.univ_nonempty
  · intro i
    have hb : (1 : ℝ) < (Fintype.card Fq : ℝ) := by exact_mod_cast Fintype.one_lt_card
    fin_cases i
    · change (0 : ℝ) = Real.logb (Fintype.card Fq : ℝ) (({0} : Finset (Fin 1 → Fq)).card : ℝ)
      simp
    · change (2 : ℝ) =
        Real.logb (Fintype.card Fq : ℝ) ((Finset.univ : Finset (Fin 2 → Fq)).card : ℝ)
      simp [Real.logb_pow, Real.logb_self_eq_one hb]

/-- **Remark 28 (`FFAK.tex:987, 1009-1011`)**: For any characteristic-`2` finite field `Fq_even`
and any finite field `Fq2`, `ℛ(example26LMUC Fq_even) ⊆ ℛ(example26LMUC Fq2)`. -/
theorem remark28_achievableRateRegion_subset
    (Fq_even Fq2 : Type*) [Field Fq_even] [Fintype Fq_even] [CharP Fq_even 2]
    [Field Fq2] [Fintype Fq2] :
    (example26LMUC Fq_even).achievableRateRegion ⊆ (example26LMUC Fq2).achievableRateRegion := by
  intro α hα
  have h0 : 0 ≤ α 0 := (example26LMUC Fq_even).achievableRateRegion_nonneg hα 0
  have h1 : 0 ≤ α 1 := (example26LMUC Fq_even).achievableRateRegion_nonneg hα 1
  have h2 : 2 * α 0 + α 1 ≤ 2 := theorem27_even_outerBound Fq_even hα
  have hz : (![(0 : ℝ), 0] : Fin (example26LMUC Fq2).n → ℝ) ∈
      (example26LMUC Fq2).achievableRateRegion := by
    have hzero : (0 : Fin (example26LMUC Fq2).n → ℝ) = ![(0 : ℝ), 0] := by
      ext i; fin_cases i <;> rfl
    rw [← hzero]
    exact (example26LMUC Fq2).zero_mem_achievableRateRegion
  have h10 : (![(1 : ℝ), 0] : Fin (example26LMUC Fq2).n → ℝ) ∈
      (example26LMUC Fq2).achievableRateRegion :=
    (example26LMUC Fq2).achievableRateRegionShot_subset_achievableRateRegion le_rfl
      (example26_rate_one_zero_mem_shot Fq2)
  have h02 : (![(0 : ℝ), 2] : Fin (example26LMUC Fq2).n → ℝ) ∈
      (example26LMUC Fq2).achievableRateRegion :=
    (example26LMUC Fq2).achievableRateRegionShot_subset_achievableRateRegion le_rfl
      (example26_rate_zero_two_mem_shot Fq2)
  set s : ℝ := α 0 + α 1 / 2
  by_cases hs : s = 0
  · have hs' : α 0 + α 1 / 2 = 0 := hs
    have ha0 : α 0 = 0 := by linarith
    have ha1 : α 1 = 0 := by linarith
    have heq : α = ![(0 : ℝ), 0] := by ext i; fin_cases i <;> assumption
    rwa [heq]
  · have hs_nonneg : 0 ≤ s := by dsimp only [s]; linarith
    have hs_pos : 0 < s := lt_of_le_of_ne hs_nonneg (Ne.symm hs)
    have hs_le : s ≤ 1 := by dsimp only [s]; linarith
    let β : Fin (example26LMUC Fq2).n → ℝ :=
      (α 0 / s) • ![(1 : ℝ), 0] + ((α 1 / 2) / s) • ![(0 : ℝ), 2]
    have hβ : β ∈ (example26LMUC Fq2).achievableRateRegion :=
      (example26LMUC Fq2).convex_achievableRateRegion h10 h02
        (div_nonneg h0 hs_pos.le) (div_nonneg (by linarith) hs_pos.le)
        (by rw [← add_div]; exact div_self hs)
    have hα_comb : s • β + (1 - s) • ![(0 : ℝ), 0] = α := by
      ext i; fin_cases i
      · change s * ((α 0 / s) * 1 + ((α 1 / 2) / s) * 0) + (1 - s) * 0 = α 0
        field_simp; ring
      · change s * ((α 0 / s) * 0 + ((α 1 / 2) / s) * 2) + (1 - s) * 0 = α 1
        field_simp; ring
    rw [← hα_comb]
    exact (example26LMUC Fq2).convex_achievableRateRegion hβ hz hs_pos.le (by linarith) (by ring)

/-- **Remark 28 (`FFAK.tex:987, 1009-1011`)**: For any characteristic-`2` finite field `Fq_even`
and any odd-characteristic finite field `Fq_odd`, `ℛ(example26LMUC Fq_even)` is strictly
contained in `ℛ(example26LMUC Fq_odd)`, and `(1, 1)` is bounded away from
`ℛ(example26LMUC Fq_even)` by `1 ≤ (2 · 1 + 1) - (2 α₁ + α₂)`. -/
theorem remark28_achievableRateRegion_ssubset
    (Fq_even Fq_odd : Type*) [Field Fq_even] [Fintype Fq_even] [CharP Fq_even 2]
    [Field Fq_odd] [Fintype Fq_odd] (hodd : ringChar Fq_odd ≠ 2) :
    (example26LMUC Fq_even).achievableRateRegion ⊂
      (example26LMUC Fq_odd).achievableRateRegion ∧
    (∀ α ∈ (example26LMUC Fq_even).achievableRateRegion,
      1 ≤ (2 * (1 : ℝ) + 1) - (2 * α 0 + α 1)) := by
  refine ⟨Set.ssubset_iff_subset_ne.mpr ⟨remark28_achievableRateRegion_subset Fq_even Fq_odd,
    fun heq ↦ ?_⟩, fun α hα ↦ by have := theorem27_even_outerBound Fq_even hα; linarith⟩
  have hnot : (![(1 : ℝ), 1] : Fin 2 → ℝ) ∉ (example26LMUC Fq_even).achievableRateRegion :=
    theorem27_even_rate_one_one_not_mem Fq_even
  rw [heq] at hnot
  exact hnot (theorem27_odd_rate_one_one_mem Fq_odd hodd)

/-- **Remark 28 (`FFAK.tex:987, 1009-1011`)**: Cardinality-parity form of strict containment
`ℛ(example26LMUC Fq_even) ⊂ ℛ(example26LMUC Fq_odd)`. -/
theorem remark28_achievableRateRegion_ssubset_of_card
    (Fq_even Fq_odd : Type*) [Field Fq_even] [Fintype Fq_even] (heven : Even (Fintype.card Fq_even))
    [Field Fq_odd] [Fintype Fq_odd] (hodd : Odd (Fintype.card Fq_odd)) :
    (example26LMUC Fq_even).achievableRateRegion ⊂
      (example26LMUC Fq_odd).achievableRateRegion ∧
    (∀ α ∈ (example26LMUC Fq_even).achievableRateRegion,
      1 ≤ (2 * (1 : ℝ) + 1) - (2 * α 0 + α 1)) := by
  have : CharP Fq_even 2 := charP_two_of_even_card heven
  exact remark28_achievableRateRegion_ssubset Fq_even Fq_odd (ringChar_ne_two_of_odd_card hodd)

/-- **Remark 28 (`FFAK.tex:1009-1011`)**: Inequality form stating
`ℛ(example26LMUC Fq_even) ≠ ℛ(example26LMUC Fq_odd)` and boundedness away of `(1, 1)`. -/
theorem remark28_achievableRateRegion_ne
    (Fq_even Fq_odd : Type*) [Field Fq_even] [Fintype Fq_even] [CharP Fq_even 2]
    [Field Fq_odd] [Fintype Fq_odd] (hodd : ringChar Fq_odd ≠ 2) :
    (example26LMUC Fq_even).achievableRateRegion ≠
      (example26LMUC Fq_odd).achievableRateRegion ∧
    (∀ α ∈ (example26LMUC Fq_even).achievableRateRegion,
      1 ≤ (2 * (1 : ℝ) + 1) - (2 * α 0 + α 1)) :=
  let h := remark28_achievableRateRegion_ssubset Fq_even Fq_odd hodd
  ⟨h.1.ne, h.2⟩

end Papers.arxiv_2309_04431
