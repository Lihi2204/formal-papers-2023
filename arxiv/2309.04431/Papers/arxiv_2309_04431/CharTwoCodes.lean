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

public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2309_04431.FieldCharacteristic

/-!
# Achievable Boundary Rates in Characteristic 2 (Proposition 29)

This module formalizes Proposition 29 (`FFAK.tex:1065-1073`) of F. R. Kschischang, F. Manganiello,
A. Ravagnani, and K. Savary, *External Codes for Multiple Unicast Networks via Interference
Alignment* (`arXiv:2309.04431v1`).

For any `1 ≤ m` and `n ≤ m`, let `𝔽_{2^m}` be a finite field of order `2^m` with ordered
`𝔽_2`-basis `{x₁, …, x_m}`. Setting
`C₁ = ⟨x₁, …, xₙ⟩_{𝔽_2}` and `C₂ = ⟨(x_i, 0), (0, x_i) | i = n + 1, …, m⟩_{𝔽_2}`,
the interference sets satisfy `IS₁(C) = f_{2,1}(C₂) = ⟨x_{n+1}, …, x_m⟩_{𝔽_2}` and
`IS₂(C) = f_{1,2}(C₁) = ⟨(x₁, x₁), …, (xₙ, xₙ)⟩_{𝔽_2}`. Hence
`C₁ ∩ IS₁(C) = {0}` and `C₂ ∩ IS₂(C) = {0}`, so `C = C₁ × C₂` is unambiguous and achieves
`(n / m, 2 (1 - n / m))` in `ℛ₁(example26LMUC Fq) ⊆ ℛ(example26LMUC Fq)` (and in
`ℛ_m(example26LMUC (ZMod 2)) ⊆ ℛ(example26LMUC (ZMod 2))`).
-/

public section

namespace Papers.arxiv_2309_04431

open Matrix BigOperators
open scoped Papers.arxiv_2309_04431

/-! ### 1. Coordinate Model Code `prop29ModelCode` over `𝔽_2^m` -/

/-- **Proposition 29 (`FFAK.tex:1071-1073`)**: Model code over `Fin m → ZMod 2` representing an
ordered `𝔽_2`-basis `{x₁, …, x_m}` of `𝔽_{2^m}`: `C₁ = ⟨x₁, …, xₙ⟩_{𝔽_2}` and
`C₂ = ⟨(x_i, 0), (0, x_i) | i = n + 1, …, m⟩_{𝔽_2}`. -/
def prop29ModelCode (m n : ℕ) : (example26LMUC (ZMod 2)).CodeOver (Fin m → ZMod 2)
  | 0 => Finset.univ.filter (fun v : Fin 1 → (Fin m → ZMod 2) ↦ ∀ k : Fin m, n ≤ k.1 → v 0 k = 0)
  | 1 => Finset.univ.filter (fun v : Fin 2 → (Fin m → ZMod 2) ↦
      ∀ k : Fin m, k.1 < n → v 0 k = 0 ∧ v 1 k = 0)

/-- Membership characterization for `prop29ModelCode m n 0`. -/
theorem mem_prop29ModelCode_zero_iff {m n : ℕ} (u : Fin ((example26LMUC (ZMod 2)).s 0) →
    (Fin m → ZMod 2)) :
    u ∈ prop29ModelCode m n 0 ↔ ∀ k : Fin m, n ≤ k.1 → u 0 k = 0 := by
  change u ∈ Finset.univ.filter
      (fun v : Fin 1 → (Fin m → ZMod 2) ↦ ∀ k : Fin m, n ≤ k.1 → v 0 k = 0) ↔ _
  simp

/-- Membership characterization for `prop29ModelCode m n 1`. -/
theorem mem_prop29ModelCode_one_iff {m n : ℕ} (v : Fin ((example26LMUC (ZMod 2)).s 1) →
    (Fin m → ZMod 2)) :
    v ∈ prop29ModelCode m n 1 ↔ ∀ k : Fin m, k.1 < n → v 0 k = 0 ∧ v 1 k = 0 := by
  change v ∈ Finset.univ.filter
      (fun w : Fin 2 → (Fin m → ZMod 2) ↦ ∀ k : Fin m, k.1 < n → w 0 k = 0 ∧ w 1 k = 0) ↔ _
  simp

/-- `prop29ModelCode m n 0` contains `0`. -/
theorem zero_mem_prop29ModelCode_zero (m n : ℕ) :
    (0 : Fin ((example26LMUC (ZMod 2)).s 0) → (Fin m → ZMod 2)) ∈ prop29ModelCode m n 0 :=
  (mem_prop29ModelCode_zero_iff _).mpr fun _ _ ↦ rfl

/-- `prop29ModelCode m n 1` contains `0`. -/
theorem zero_mem_prop29ModelCode_one (m n : ℕ) :
    (0 : Fin ((example26LMUC (ZMod 2)).s 1) → (Fin m → ZMod 2)) ∈ prop29ModelCode m n 1 :=
  (mem_prop29ModelCode_one_iff _).mpr fun _ _ ↦ ⟨rfl, rfl⟩

/-- `prop29ModelCode m n 0` is closed under subtraction. -/
theorem prop29ModelCode_zero_sub {m n : ℕ}
    {u₁ u₂ : Fin ((example26LMUC (ZMod 2)).s 0) → (Fin m → ZMod 2)}
    (hu₁ : u₁ ∈ prop29ModelCode m n 0) (hu₂ : u₂ ∈ prop29ModelCode m n 0) :
    u₁ - u₂ ∈ prop29ModelCode m n 0 := by
  rw [mem_prop29ModelCode_zero_iff] at hu₁ hu₂ ⊢
  intro k hk
  simp [hu₁ k hk, hu₂ k hk]

/-- `prop29ModelCode m n 1` is closed under subtraction. -/
theorem prop29ModelCode_one_sub {m n : ℕ}
    {v₁ v₂ : Fin ((example26LMUC (ZMod 2)).s 1) → (Fin m → ZMod 2)}
    (hv₁ : v₁ ∈ prop29ModelCode m n 1) (hv₂ : v₂ ∈ prop29ModelCode m n 1) :
    v₁ - v₂ ∈ prop29ModelCode m n 1 := by
  rw [mem_prop29ModelCode_one_iff] at hv₁ hv₂ ⊢
  intro k hk
  exact ⟨by simp [(hv₁ k hk).1, (hv₂ k hk).1], by simp [(hv₁ k hk).2, (hv₂ k hk).2]⟩

/-! ### 2. Cardinalities of `C₁` and `C₂` -/

/-- Parameterization of `prop29ModelCode m n 0` by `Fin n → ZMod 2` via zero-extension. -/
def prop29Embed0 (m n : ℕ) (u : Fin n → ZMod 2) :
    Fin ((example26LMUC (ZMod 2)).s 0) → (Fin m → ZMod 2) :=
  fun _ k ↦ if h : k.1 < n then u ⟨k.1, h⟩ else 0

/-- `prop29Embed0 m n` is injective whenever `n ≤ m`. -/
theorem prop29Embed0_injective {m n : ℕ} (hn : n ≤ m) :
    Function.Injective (prop29Embed0 m n) := by
  intro u₁ u₂ h; ext i
  have hk := congrFun (congrFun h 0) ⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩
  simpa [prop29Embed0, i.2] using hk

/-- The image of `Finset.univ` under `prop29Embed0 m n` equals `prop29ModelCode m n 0`. -/
theorem image_prop29Embed0_eq {m n : ℕ} (hn : n ≤ m) :
    (Finset.univ : Finset (Fin n → ZMod 2)).image (prop29Embed0 m n) = prop29ModelCode m n 0 := by
  ext v
  rw [Finset.mem_image, mem_prop29ModelCode_zero_iff]
  refine ⟨fun ⟨u, _, h⟩ k hk ↦ by simp [← h, prop29Embed0, hk],
    fun hv ↦ ⟨fun i ↦ v 0 ⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩, Finset.mem_univ _, ?_⟩⟩
  ext a k; fin_cases a; dsimp [prop29Embed0]
  split_ifs with hlt
  · rfl
  · exact (hv k (Nat.le_of_not_lt hlt)).symm

/-- `|C₁| = 2^n` for `prop29ModelCode m n` when `n ≤ m`. -/
theorem card_prop29ModelCode_zero {m n : ℕ} (hn : n ≤ m) :
    (prop29ModelCode m n 0).card = 2 ^ n := by
  rw [← image_prop29Embed0_eq hn, Finset.card_image_of_injective _ (prop29Embed0_injective hn)]
  simp

/-- Parameterization of `prop29ModelCode m n 1` by `Fin 2 → Fin (m - n) → ZMod 2`. -/
def prop29Embed1 (m n : ℕ) (u : Fin 2 → Fin (m - n) → ZMod 2) :
    Fin ((example26LMUC (ZMod 2)).s 1) → (Fin m → ZMod 2) :=
  fun a k ↦ if h : k.1 < n then 0 else u a ⟨k.1 - n, by omega⟩

/-- `prop29Embed1 m n` is injective whenever `n ≤ m`. -/
theorem prop29Embed1_injective {m n : ℕ} (hn : n ≤ m) :
    Function.Injective (prop29Embed1 m n) := by
  intro u₁ u₂ h; ext a j
  have hk := congrFun (congrFun h a) ⟨n + j.1, by omega⟩
  have hnot : ¬ (n + j.1 < n) := by omega
  dsimp [prop29Embed1] at hk
  rw [dite_eq_right_of_eq_false (eq_false hnot), dite_eq_right_of_eq_false (eq_false hnot)] at hk
  have hsub : (⟨n + j.1 - n, by omega⟩ : Fin (m - n)) = j := by ext; dsimp; omega
  rwa [hsub] at hk

/-- The image of `Finset.univ` under `prop29Embed1 m n` equals `prop29ModelCode m n 1`. -/
theorem image_prop29Embed1_eq {m n : ℕ} (hn : n ≤ m) :
    (Finset.univ : Finset (Fin 2 → Fin (m - n) → ZMod 2)).image (prop29Embed1 m n) =
      prop29ModelCode m n 1 := by
  ext v
  rw [Finset.mem_image, mem_prop29ModelCode_one_iff]
  refine ⟨fun ⟨u, _, h⟩ k hk ↦ by simp [← h, prop29Embed1, hk],
    fun hv ↦ ⟨fun a j ↦ v a ⟨n + j.1, by omega⟩, Finset.mem_univ _, ?_⟩⟩
  ext a k; dsimp [prop29Embed1]
  split_ifs with hlt
  · fin_cases a
    · exact (hv k hlt).1.symm
    · exact (hv k hlt).2.symm
  · congr 1; ext; dsimp; omega

/-- `|C₂| = 2^{2(m - n)}` for `prop29ModelCode m n` when `n ≤ m`. -/
theorem card_prop29ModelCode_one {m n : ℕ} (hn : n ≤ m) :
    (prop29ModelCode m n 1).card = 2 ^ (2 * (m - n)) := by
  rw [← image_prop29Embed1_eq hn, Finset.card_image_of_injective _ (prop29Embed1_injective hn)]
  simp [← pow_mul, mul_comm]

/-- Each component codebook of `prop29ModelCode m n` is nonempty when `n ≤ m`. -/
theorem prop29ModelCode_nonempty {m n : ℕ} (hn : n ≤ m)
    (i : Fin (example26LMUC (ZMod 2)).n) : (prop29ModelCode m n i).Nonempty := by
  rw [← Finset.card_pos]; fin_cases i
  · change 0 < (prop29ModelCode m n 0).card; rw [card_prop29ModelCode_zero hn]; positivity
  · change 0 < (prop29ModelCode m n 1).card; rw [card_prop29ModelCode_one hn]; positivity

/-! ### 3. Interference Sets `IS₁(C)`, `IS₂(C)` and Trivial Intersection (`C_i ∩ IS_i(C) = {0}`) -/

/-- **Proposition 29 (`FFAK.tex:1072`)**: `IS₁(prop29ModelCode m n) = ⟨x_{n+1}, …, x_m⟩_{𝔽_2}`,
consisting precisely of vectors supported on coordinates `k ≥ n`. -/
theorem prop29ModelCode_mem_interferenceSet_zero_iff (m n : ℕ)
    (w : Fin ((example26LMUC (ZMod 2)).t 0) → (Fin m → ZMod 2)) :
    w ∈ (example26LMUC (ZMod 2)).interferenceSet (prop29ModelCode m n) 0 ↔
      ∀ k : Fin m, k.1 < n → w 0 k = 0 := by
  rw [example26_mem_interferenceSet_zero_iff]
  constructor
  · rintro ⟨v, hv, hsum⟩ k hk
    have hv' := (mem_prop29ModelCode_one_iff v).mp hv k hk
    rw [← hsum]; simp [hv'.1, hv'.2]
  · intro hw
    refine ⟨![w 0, 0], (mem_prop29ModelCode_one_iff _).mpr fun k hk ↦ ⟨hw k hk, rfl⟩, ?_⟩
    change w 0 + (0 : Fin m → ZMod 2) = w 0
    exact add_zero (w 0)

/-- **Proposition 29 (`FFAK.tex:1072`)**:
`IS₂(prop29ModelCode m n) = ⟨(x₁, x₁), …, (xₙ, xₙ)⟩_{𝔽_2}`, consisting precisely of pairs `(u, u)`
with `u ∈ ⟨x₁, …, xₙ⟩_{𝔽_2}`. -/
theorem prop29ModelCode_mem_interferenceSet_one_iff (m n : ℕ)
    (w : Fin ((example26LMUC (ZMod 2)).t 1) → (Fin m → ZMod 2)) :
    w ∈ (example26LMUC (ZMod 2)).interferenceSet (prop29ModelCode m n) 1 ↔
      w 0 = w 1 ∧ ∀ k : Fin m, n ≤ k.1 → w 0 k = 0 := by
  rw [example26_mem_interferenceSet_one_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨rfl, (mem_prop29ModelCode_zero_iff u).mp hu⟩
  · rintro ⟨h01, hw⟩
    refine ⟨fun _ ↦ w 0, (mem_prop29ModelCode_zero_iff _).mpr hw, ?_⟩
    ext a k; fin_cases a
    · rfl
    · exact congrFun h01 k

/-- `IS₁(prop29ModelCode m n)` is closed under subtraction. -/
theorem prop29ModelCode_interferenceSet_zero_sub {m n : ℕ}
    {s₁ s₂ : Fin ((example26LMUC (ZMod 2)).t 0) → (Fin m → ZMod 2)}
    (hs₁ : s₁ ∈ (example26LMUC (ZMod 2)).interferenceSet (prop29ModelCode m n) 0)
    (hs₂ : s₂ ∈ (example26LMUC (ZMod 2)).interferenceSet (prop29ModelCode m n) 0) :
    s₁ - s₂ ∈ (example26LMUC (ZMod 2)).interferenceSet (prop29ModelCode m n) 0 := by
  rw [prop29ModelCode_mem_interferenceSet_zero_iff] at hs₁ hs₂ ⊢
  intro k hk
  simp [hs₁ k hk, hs₂ k hk]

/-- `IS₂(prop29ModelCode m n)` is closed under subtraction. -/
theorem prop29ModelCode_interferenceSet_one_sub {m n : ℕ}
    {s₁ s₂ : Fin ((example26LMUC (ZMod 2)).t 1) → (Fin m → ZMod 2)}
    (hs₁ : s₁ ∈ (example26LMUC (ZMod 2)).interferenceSet (prop29ModelCode m n) 1)
    (hs₂ : s₂ ∈ (example26LMUC (ZMod 2)).interferenceSet (prop29ModelCode m n) 1) :
    s₁ - s₂ ∈ (example26LMUC (ZMod 2)).interferenceSet (prop29ModelCode m n) 1 := by
  rw [prop29ModelCode_mem_interferenceSet_one_iff] at hs₁ hs₂ ⊢
  refine ⟨?_, fun k hk ↦ by simp [hs₁.2 k hk, hs₂.2 k hk]⟩
  simp [hs₁.1, hs₂.1]

/-- **Proposition 29 (`FFAK.tex:1072-1073`)**: `C₁ ∩ IS₁(C) = {0}` for `prop29ModelCode m n`. -/
theorem prop29ModelCode_inter_interferenceSet_zero (m n : ℕ) :
    prop29ModelCode m n 0 ∩ (example26LMUC (ZMod 2)).interferenceSet (prop29ModelCode m n) 0 =
      {0} := by
  ext x
  rw [Finset.mem_inter, Finset.mem_singleton, mem_prop29ModelCode_zero_iff,
    prop29ModelCode_mem_interferenceSet_zero_iff]
  constructor
  · rintro ⟨hxC, hxIS⟩
    ext a k; fin_cases a
    by_cases hlt : k.1 < n
    · exact hxIS k hlt
    · exact hxC k (Nat.le_of_not_lt hlt)
  · rintro rfl
    exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- **Proposition 29 (`FFAK.tex:1072-1073`)**: `C₂ ∩ IS₂(C) = {0}` for `prop29ModelCode m n`. -/
theorem prop29ModelCode_inter_interferenceSet_one (m n : ℕ) :
    prop29ModelCode m n 1 ∩ (example26LMUC (ZMod 2)).interferenceSet (prop29ModelCode m n) 1 =
      {0} := by
  ext x
  rw [Finset.mem_inter, Finset.mem_singleton, mem_prop29ModelCode_one_iff,
    prop29ModelCode_mem_interferenceSet_one_iff]
  constructor
  · rintro ⟨hxC, h01, hxIS⟩
    ext a k
    by_cases hlt : k.1 < n
    · fin_cases a
      · exact (hxC k hlt).1
      · exact (hxC k hlt).2
    · have hge : n ≤ k.1 := Nat.le_of_not_lt hlt
      fin_cases a
      · exact hxIS k hge
      · change x 1 k = 0; rw [← h01]; exact hxIS k hge
  · rintro rfl
    exact ⟨fun _ _ ↦ ⟨rfl, rfl⟩, rfl, fun _ _ ↦ rfl⟩

/-- **Proposition 29 (`FFAK.tex:1071-1073`)**: `prop29ModelCode m n` is unambiguous for
`example26LMUC (ZMod 2)` because `C₁ ∩ IS₁(C) = {0}` and `C₂ ∩ IS₂(C) = {0}`. -/
theorem prop29ModelCode_isUnambiguous (m n : ℕ) :
    (example26LMUC (ZMod 2)).IsUnambiguous (prop29ModelCode m n) := by
  rw [(example26LMUC (ZMod 2)).isUnambiguous_iff]
  intro i x₁ x₂ hx₁ hx₂ hne; rw [Finset.disjoint_left]; intro y hy₁ hy₂
  apply hne
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [(example26LMUC (ZMod 2)).fanOutWord_eq_translate_interferenceSet] at hy₁ hy₂
    rcases Finset.mem_image.mp hy₁ with ⟨s₁, hs₁, hs₁_eq⟩
    rcases Finset.mem_image.mp hy₂ with ⟨s₂, hs₂, hs₂_eq⟩
    rw [example26_actMatrix_block00] at hs₁_eq hs₂_eq
    have hdiff : x₁ - x₂ = s₂ - s₁ := by
      rw [sub_eq_sub_iff_add_eq_add, add_comm s₂ x₂]; exact hs₁_eq.trans hs₂_eq.symm
    have hmemC : x₁ - x₂ ∈ prop29ModelCode m n 0 := prop29ModelCode_zero_sub hx₁ hx₂
    have hmemIS : x₁ - x₂ ∈
        (example26LMUC (ZMod 2)).interferenceSet (prop29ModelCode m n) 0 := by
      rw [hdiff]; exact prop29ModelCode_interferenceSet_zero_sub hs₂ hs₁
    have hinter : x₁ - x₂ ∈ ({0} : Finset _) := by
      rw [← prop29ModelCode_inter_interferenceSet_zero m n]
      exact Finset.mem_inter.mpr ⟨hmemC, hmemIS⟩
    exact sub_eq_zero.mp (Finset.mem_singleton.mp hinter)
  · have hi1 : i = 1 := by
      fin_cases i
      · exact False.elim (hi0 rfl)
      · rfl
    subst hi1
    rw [(example26LMUC (ZMod 2)).fanOutWord_eq_translate_interferenceSet] at hy₁ hy₂
    rcases Finset.mem_image.mp hy₁ with ⟨s₁, hs₁, hs₁_eq⟩
    rcases Finset.mem_image.mp hy₂ with ⟨s₂, hs₂, hs₂_eq⟩
    rw [example26_actMatrix_block11] at hs₁_eq hs₂_eq
    have hdiff : x₁ - x₂ = s₂ - s₁ := by
      rw [sub_eq_sub_iff_add_eq_add, add_comm s₂ x₂]; exact hs₁_eq.trans hs₂_eq.symm
    have hmemC : x₁ - x₂ ∈ prop29ModelCode m n 1 := prop29ModelCode_one_sub hx₁ hx₂
    have hmemIS : x₁ - x₂ ∈
        (example26LMUC (ZMod 2)).interferenceSet (prop29ModelCode m n) 1 := by
      rw [hdiff]; exact prop29ModelCode_interferenceSet_one_sub hs₂ hs₁
    have hinter : x₁ - x₂ ∈ ({0} : Finset _) := by
      rw [← prop29ModelCode_inter_interferenceSet_one m n]
      exact Finset.mem_inter.mpr ⟨hmemC, hmemIS⟩
    exact sub_eq_zero.mp (Finset.mem_singleton.mp hinter)

/-! ### 4. Proposition 29 Over Any Field `𝔽_{2^m}` and Over `extField (ZMod 2) m` -/

/-- Canonical `𝔽_2`-linear equivalence `(Fin m → ZMod 2) ≃ₗ[ZMod 2] extField (ZMod 2) m` for
`m ≥ 1` (`FFAK.tex:1072`). -/
noncomputable def prop29BasisEquiv {m : ℕ} (hm : 1 ≤ m) :
    (Fin m → ZMod 2) ≃ₗ[ZMod 2] extField (ZMod 2) m :=
  LinearEquiv.ofFinrankEq (Fin m → ZMod 2) (extField (ZMod 2) m) (by simp [hm])

/-- The `m`-external code for `example26LMUC (ZMod 2)` obtained by transporting
`prop29ModelCode m n` along `prop29BasisEquiv hm`. -/
noncomputable def prop29ExternalCode {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (example26LMUC (ZMod 2)).ExternalCode m :=
  LMUC.CodeOver.mapEquiv (example26LMUC (ZMod 2)) (prop29BasisEquiv hm) (prop29ModelCode m n)

/-- Real logarithm identity `log_{2^m}(2^k) = k / m`. -/
theorem logb_two_pow_eq_div (m k : ℕ) :
    Real.logb ((2 : ℝ) ^ m) ((2 : ℝ) ^ k) = (k : ℝ) / (m : ℝ) := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  rw [Real.logb, Real.log_pow, Real.log_pow]; exact mul_div_mul_right (k : ℝ) (m : ℝ) hlog2

private theorem prop29_rate_eq_logb {m n : ℕ} (hm : 1 ≤ m) (hn : n ≤ m)
    (i : Fin (example26LMUC (ZMod 2)).n) :
    (![(n : ℝ) / (m : ℝ), 2 * (1 - (n : ℝ) / (m : ℝ))] :
      Fin (example26LMUC (ZMod 2)).n → ℝ) i =
      Real.logb ((2 : ℝ) ^ m) ((prop29ModelCode m n i).card : ℝ) := by
  fin_cases i
  · change (n : ℝ) / (m : ℝ) = Real.logb ((2 : ℝ) ^ m) ((prop29ModelCode m n 0).card : ℝ)
    rw [card_prop29ModelCode_zero hn, Nat.cast_pow, Nat.cast_ofNat, logb_two_pow_eq_div m n]
  · change 2 * (1 - (n : ℝ) / (m : ℝ)) =
      Real.logb ((2 : ℝ) ^ m) ((prop29ModelCode m n 1).card : ℝ)
    rw [card_prop29ModelCode_one hn, Nat.cast_pow, Nat.cast_ofNat,
      logb_two_pow_eq_div m (2 * (m - n))]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hn]; field_simp [hm_ne]

/-- **Proposition 29 (`FFAK.tex:1065-1073`)**: For any `1 ≤ m` and `n ≤ m`,
`(n / m, 2 (1 - n / m)) ∈ ℛ_m(example26LMUC (ZMod 2))`. -/
theorem proposition29_achievable_rate_shot {m n : ℕ} (hm : 1 ≤ m) (hn : n ≤ m) :
    (![(n : ℝ) / (m : ℝ), 2 * (1 - (n : ℝ) / (m : ℝ))] :
      Fin (example26LMUC (ZMod 2)).n → ℝ) ∈
      (example26LMUC (ZMod 2)).achievableRateRegionShot m := by
  rw [(example26LMUC (ZMod 2)).mem_achievableRateRegionShot_iff]
  refine ⟨prop29ExternalCode hm n,
    (prop29ModelCode_isUnambiguous m n).mapEquiv
      (example26LMUC (ZMod 2)) (prop29BasisEquiv hm), fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [prop29ExternalCode, LMUC.CodeOver.nonempty_mapEquiv]; exact prop29ModelCode_nonempty hn i
  · have hcard2 : (Fintype.card (ZMod 2) : ℝ) = 2 := by exact_mod_cast ZMod.card 2
    rw [prop29ExternalCode, LMUC.CodeOver.card_mapEquiv, hcard2]; exact prop29_rate_eq_logb hm hn i

/-- **Proposition 29 (`FFAK.tex:1065-1069`)**: For any `1 ≤ m` and `n ≤ m`,
`(n / m, 2 (1 - n / m)) ∈ ℛ(example26LMUC (ZMod 2))`. -/
theorem proposition29_achievable_rate {m n : ℕ} (hm : 1 ≤ m) (hn : n ≤ m) :
    (![(n : ℝ) / (m : ℝ), 2 * (1 - (n : ℝ) / (m : ℝ))] :
      Fin (example26LMUC (ZMod 2)).n → ℝ) ∈ (example26LMUC (ZMod 2)).achievableRateRegion :=
  (example26LMUC (ZMod 2)).achievableRateRegionShot_subset_achievableRateRegion hm
    (proposition29_achievable_rate_shot hm hn)

/-- **Proposition 29 (`FFAK.tex:1065-1073`)**: For any finite field `Fq` of cardinality `2^m`
(`𝔽_{2^m}`) and any `n ≤ m`, `(n / m, 2 (1 - n / m))` belongs to `ℛ₁(example26LMUC Fq)` and hence
to `ℛ(example26LMUC Fq)`. -/
theorem proposition29_achievable_rate_of_card_eq_two_pow {Fq : Type*} [Field Fq] [Fintype Fq]
    {m n : ℕ} (hq : Fintype.card Fq = 2 ^ m) (hn : n ≤ m) :
    (![(n : ℝ) / (m : ℝ), 2 * (1 - (n : ℝ) / (m : ℝ))] :
      Fin (example26LMUC Fq).n → ℝ) ∈ (example26LMUC Fq).achievableRateRegionShot 1 ∧
    (![(n : ℝ) / (m : ℝ), 2 * (1 - (n : ℝ) / (m : ℝ))] :
      Fin (example26LMUC Fq).n → ℝ) ∈ (example26LMUC Fq).achievableRateRegion := by
  have hm_ne : m ≠ 0 := by
    intro hm0
    have h1 : 1 < Fintype.card Fq := Fintype.one_lt_card
    rw [hq, hm0, pow_zero] at h1
    exact lt_irrefl 1 h1
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm_ne
  have heven : Even (Fintype.card Fq) := by
    rw [hq, even_iff_two_dvd]
    exact dvd_pow_self 2 hm_ne
  have : CharP Fq 2 := charP_two_of_even_card heven
  let : Algebra (ZMod 2) Fq := ZMod.algebra Fq 2
  have hcard_finrank : Fintype.card Fq = Fintype.card (ZMod 2) ^ Module.finrank (ZMod 2) Fq :=
    Module.card_eq_pow_finrank
  rw [hq, ZMod.card 2] at hcard_finrank
  have hfin : Module.finrank (ZMod 2) Fq = m :=
    (Nat.pow_right_injective (by norm_num) hcard_finrank).symm
  have hfin_eq : Module.finrank (ZMod 2) (Fin m → ZMod 2) = Module.finrank (ZMod 2) Fq := by
    rw [Module.finrank_fin_fun, hfin]
  let φ : (Fin m → ZMod 2) ≃ₗ[ZMod 2] Fq :=
    LinearEquiv.ofFinrankEq (Fin m → ZMod 2) Fq hfin_eq
  let C : (example26LMUC Fq).CodeOver Fq :=
    LMUC.CodeOver.mapEquiv (example26LMUC (ZMod 2)) φ (prop29ModelCode m n)
  have hshot :
      (![(n : ℝ) / (m : ℝ), 2 * (1 - (n : ℝ) / (m : ℝ))] :
        Fin (example26LMUC Fq).n → ℝ) ∈ (example26LMUC Fq).achievableRateRegionShot 1 := by
    classical
    rw [(example26LMUC Fq).mem_achievableRateRegionShot_one_iff]
    refine ⟨C, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [← example26_isUnambiguous_iff_indep (Fq := ZMod 2) (R := Fq)]
      exact (prop29ModelCode_isUnambiguous m n).mapEquiv (example26LMUC (ZMod 2)) φ
    · dsimp only [C]
      rw [LMUC.CodeOver.nonempty_mapEquiv]
      exact prop29ModelCode_nonempty hn i
    · have hcard : (Fintype.card Fq : ℝ) = (2 : ℝ) ^ m := by
        rw [hq]; norm_cast
      dsimp only [C]
      rw [LMUC.CodeOver.card_mapEquiv, hcard]
      exact prop29_rate_eq_logb hm hn i
  exact ⟨hshot,
    (example26LMUC Fq).achievableRateRegionShot_subset_achievableRateRegion le_rfl hshot⟩

/-- **Proposition 29 (`FFAK.tex:1066-1068`)**: Viewing `ℒ` as the `2^m`-LMUC
`example26LMUC (extField (ZMod 2) m)` over `𝔽_{2^m}`, for any `1 ≤ m` and `n ≤ m`,
`(n / m, 2 (1 - n / m))` belongs to `ℛ₁(ℒ)` and `ℛ(ℒ)`. -/
theorem proposition29_achievable_rate_over_extField {m n : ℕ} (hm : 1 ≤ m) (hn : n ≤ m) :
    (![(n : ℝ) / (m : ℝ), 2 * (1 - (n : ℝ) / (m : ℝ))] :
      Fin (example26LMUC (extField (ZMod 2) m)).n → ℝ) ∈
      (example26LMUC (extField (ZMod 2) m)).achievableRateRegionShot 1 ∧
    (![(n : ℝ) / (m : ℝ), 2 * (1 - (n : ℝ) / (m : ℝ))] :
      Fin (example26LMUC (extField (ZMod 2) m)).n → ℝ) ∈
      (example26LMUC (extField (ZMod 2) m)).achievableRateRegion :=
  proposition29_achievable_rate_of_card_eq_two_pow
    (by rw [card_extField (ZMod 2) hm, ZMod.card 2]) hn

end Papers.arxiv_2309_04431
