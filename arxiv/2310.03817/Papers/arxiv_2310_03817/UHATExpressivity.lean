module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Barcelo, Alexander Kozachinskiy,
   Anthony Widjaja Lin, Vladimir Podolskii, "Logical Languages Accepted by Transformer Encoders
   with Hard Attention", arXiv:2310.03817, https://arxiv.org/abs/2310.03817. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03817.Defs

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2310_03817.Kamp
import Papers.arxiv_2310_03817.TransformerCombinators

/-!
# UHAT Expressivity: Proposition 3 (`LTL(Mon) ⊆ UHAT`) and Theorem 1 (`FO(Mon) ⊆ UHAT`)

This module proves unconditionally under standard Lean axioms:

- `uhatAngle`, `nextScore_strict_max`, `untilScore_strict_max`: strict uniqueness of the
  trigonometric attention scores used for the `X` (next) and `U` (until) operators
  (`main.tex` §3.3, also reused in `AHATExpressivity.lean`).
- `ltlMon_uhat_accepted`: **Proposition 3** (`\label{main:ltl}`, `main.tex:352-355`), showing that
  every `LTL(Mon)`-definable language over a finite alphabet is accepted by a Unique Hard Attention
  Transformer (`UHAT`).
- `foMon_uhat_accepted`: **Theorem 1** (`\label{main:fo}`, `main.tex:317-320`), showing that every
  `FO(Mon)`-definable language over a finite alphabet is accepted by a `UHAT`.

Note on `U` (`untilOp`): in `main.tex:414` the proof defines `j_i` as the minimal `j ≥ i` where
`φ` fails, which needs `χ := φ ∧ ¬ψ` instead of `φ` when `ψ` holds while `φ` also holds (e.g.,
`⊤ U a`). Using `χ := φ ∧ ¬ψ` and zeroing `χ` at `n - 1` via Lemma 1 (`lastPosUHAT`), we have
`(w, i) ⊨ φ U ψ ↔ (w, j_i) ⊨ ψ` unconditionally with strict uniqueness of the maximizer `j_i`.

All declarations live inside `namespace Papers.arxiv_2310_03817`.
-/

public section

namespace Papers.arxiv_2310_03817

/-! ### 1. Trigonometric Positional Angles and Strict Attention Uniqueness -/

/-- The positional angle `α_i = π * (1 - 2^{-i}) / 10` (`main.tex:405`). -/
noncomputable def uhatAngle (i : ℕ) : ℝ :=
  Real.pi * (1 - (2 : ℝ)⁻¹ ^ i) / 10

/-- Angle difference formula `α_i - α_j = π * (2^{-j} - 2^{-i}) / 10`. -/
theorem uhatAngle_sub (i j : ℕ) :
    uhatAngle i - uhatAngle j = Real.pi * ((2 : ℝ)⁻¹ ^ j - (2 : ℝ)⁻¹ ^ i) / 10 := by
  unfold uhatAngle
  ring

/-- `0 < (2 : ℝ)⁻¹ ^ k`. -/
private theorem inv_two_pow_pos (k : ℕ) : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by
  positivity

/-- `(2 : ℝ)⁻¹ ^ k ≤ 1`. -/
private theorem inv_two_pow_le_one (k : ℕ) : (2 : ℝ)⁻¹ ^ k ≤ 1 := by
  exact pow_le_one₀ (by norm_num) (by norm_num)

/-- Monotonicity of `k ↦ (2 : ℝ)⁻¹ ^ k`: `a ≤ b → 2^{-b} ≤ 2^{-a}`. -/
private theorem inv_two_pow_anti {a b : ℕ} (h : a ≤ b) :
    (2 : ℝ)⁻¹ ^ b ≤ (2 : ℝ)⁻¹ ^ a := by
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h

/-- Strict monotonicity of `k ↦ (2 : ℝ)⁻¹ ^ k`: `a < b → 2^{-b} < 2^{-a}`. -/
private theorem inv_two_pow_strictAnti {a b : ℕ} (h : a < b) :
    (2 : ℝ)⁻¹ ^ b < (2 : ℝ)⁻¹ ^ a := by
  exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) h

/-- Cosine comparison for `uhatAngle`: smaller `|2^{-j} - 2^{-i}|` gives strictly larger cosine. -/
theorem cos_uhatAngle_strict_of_abs_lt {i j₁ j₂ : ℕ}
    (h : |(2 : ℝ)⁻¹ ^ j₁ - (2 : ℝ)⁻¹ ^ i| < |(2 : ℝ)⁻¹ ^ j₂ - (2 : ℝ)⁻¹ ^ i|) :
    Real.cos (uhatAngle i - uhatAngle j₂) < Real.cos (uhatAngle i - uhatAngle j₁) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have habs_eq : ∀ k : ℕ, |uhatAngle i - uhatAngle k| =
      (Real.pi / 10) * |(2 : ℝ)⁻¹ ^ k - (2 : ℝ)⁻¹ ^ i| := by
    intro k
    rw [uhatAngle_sub, show Real.pi * ((2 : ℝ)⁻¹ ^ k - (2 : ℝ)⁻¹ ^ i) / 10 =
      (Real.pi / 10) * ((2 : ℝ)⁻¹ ^ k - (2 : ℝ)⁻¹ ^ i) by ring, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 10)]
  have hmem : ∀ k : ℕ, |uhatAngle i - uhatAngle k| ∈ Set.Icc (0 : ℝ) Real.pi := by
    intro k
    rw [habs_eq k]
    have h0 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := inv_two_pow_pos k
    have h1 : (2 : ℝ)⁻¹ ^ k ≤ 1 := inv_two_pow_le_one k
    have hi0 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ i := inv_two_pow_pos i
    have hi1 : (2 : ℝ)⁻¹ ^ i ≤ 1 := inv_two_pow_le_one i
    have habs_le : |(2 : ℝ)⁻¹ ^ k - (2 : ℝ)⁻¹ ^ i| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    refine ⟨by positivity, ?_⟩
    nlinarith
  have hlt : |uhatAngle i - uhatAngle j₁| < |uhatAngle i - uhatAngle j₂| := by
    rw [habs_eq j₁, habs_eq j₂]
    exact mul_lt_mul_of_pos_left h (by positivity)
  have hcos := Real.strictAntiOn_cos (hmem j₁) (hmem j₂) hlt
  rwa [Real.cos_abs, Real.cos_abs] at hcos

/-- Strict uniqueness of the `X`-operator attention score at `j = i + 1` (`main.tex:407-410`). -/
theorem nextScore_strict_max {n : ℕ} (i j : Fin n) (hi : i.val + 1 < n)
    (hj : j ≠ ⟨i.val + 1, hi⟩) :
    Real.cos (uhatAngle i.val - uhatAngle j.val) + (-1 : ℝ) ^ (i.val + j.val + 1) * 10 <
      Real.cos (uhatAngle i.val - uhatAngle (i.val + 1)) +
        (-1 : ℝ) ^ (i.val + (i.val + 1) + 1) * 10 := by
  have heven_rhs : (-1 : ℝ) ^ (i.val + (i.val + 1) + 1) = 1 := by
    rw [show i.val + (i.val + 1) + 1 = 2 * (i.val + 1) by omega, pow_mul]
    norm_num
  rw [heven_rhs, one_mul]
  by_cases hpar : Even (i.val + j.val)
  · obtain ⟨k, hk⟩ := hpar
    have hodd : (-1 : ℝ) ^ (i.val + j.val + 1) = -1 := by
      rw [hk, show k + k + 1 = 2 * k + 1 by omega, pow_add, pow_mul]
      norm_num
    rw [hodd]
    have hle := Real.cos_le_one (uhatAngle i.val - uhatAngle j.val)
    have hge := Real.neg_one_le_cos (uhatAngle i.val - uhatAngle (i.val + 1))
    linarith
  · rw [Nat.not_even_iff_odd] at hpar
    obtain ⟨k, hk⟩ := hpar
    have heven : (-1 : ℝ) ^ (i.val + j.val + 1) = 1 := by
      rw [hk, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]
      norm_num
    rw [heven, one_mul]
    have hne_i : j.val ≠ i.val := by omega
    have hne_succ : j.val ≠ i.val + 1 := fun h ↦ hj (Fin.ext h)
    have habs_succ : |(2 : ℝ)⁻¹ ^ (i.val + 1) - (2 : ℝ)⁻¹ ^ i.val| = (2 : ℝ)⁻¹ ^ (i.val + 1) := by
      have hsub : (2 : ℝ)⁻¹ ^ (i.val + 1) - (2 : ℝ)⁻¹ ^ i.val = -((2 : ℝ)⁻¹ ^ (i.val + 1)) := by
        rw [pow_succ]; ring
      rw [hsub, abs_neg, abs_of_pos (inv_two_pow_pos _)]
    have habs_lt : |(2 : ℝ)⁻¹ ^ (i.val + 1) - (2 : ℝ)⁻¹ ^ i.val| <
        |(2 : ℝ)⁻¹ ^ j.val - (2 : ℝ)⁻¹ ^ i.val| := by
      rw [habs_succ]
      rcases lt_or_gt_of_ne hne_i with hlt | hgt
      · have hle : j.val + 1 ≤ i.val := hlt
        have hpow : (2 : ℝ)⁻¹ ^ i.val ≤ (2 : ℝ)⁻¹ ^ (j.val + 1) := inv_two_pow_anti hle
        have h2 : 2 * (2 : ℝ)⁻¹ ^ i.val ≤ (2 : ℝ)⁻¹ ^ j.val := by
          rw [pow_succ] at hpow; linarith
        have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (i.val + 1) := inv_two_pow_pos _
        have hEq : (2 : ℝ)⁻¹ ^ i.val = 2 * (2 : ℝ)⁻¹ ^ (i.val + 1) := by rw [pow_succ]; ring
        have hdiff : (2 : ℝ)⁻¹ ^ i.val ≤ (2 : ℝ)⁻¹ ^ j.val - (2 : ℝ)⁻¹ ^ i.val := by linarith
        rw [abs_of_nonneg (by linarith)]
        linarith
      · have hge2 : i.val + 2 ≤ j.val := by omega
        have hlt2 : (2 : ℝ)⁻¹ ^ j.val < (2 : ℝ)⁻¹ ^ (i.val + 1) :=
          inv_two_pow_strictAnti (by omega)
        have hEq : (2 : ℝ)⁻¹ ^ i.val = 2 * (2 : ℝ)⁻¹ ^ (i.val + 1) := by rw [pow_succ]; ring
        have hneg : (2 : ℝ)⁻¹ ^ j.val - (2 : ℝ)⁻¹ ^ i.val ≤ 0 := by
          have := inv_two_pow_pos (i.val + 1); linarith
        rw [abs_of_nonpos hneg]
        linarith
    linarith [cos_uhatAngle_strict_of_abs_lt habs_lt]

/-- Strict uniqueness of the `U`-operator attention score at the minimal `j₀ ≥ i` with `b j₀ = 0`
(`main.tex:427-429`). -/
theorem untilScore_strict_max {n : ℕ} (b : Fin n → ℝ) (hb : ∀ k, b k = 0 ∨ b k = 1)
    (i j₀ : Fin n) (hij₀ : i ≤ j₀) (hb0 : b j₀ = 0)
    (hmin : ∀ k : Fin n, i ≤ k → k < j₀ → b k = 1) (j : Fin n) (hj : j ≠ j₀) :
    Real.cos (uhatAngle i.val - uhatAngle j.val) - 10 * b j <
      Real.cos (uhatAngle i.val - uhatAngle j₀.val) - 10 * b j₀ := by
  rw [hb0, mul_zero, sub_zero]
  rcases hb j with hbj0 | hbj1
  · rw [hbj0, mul_zero, sub_zero]
    have habs_j0 : |(2 : ℝ)⁻¹ ^ j₀.val - (2 : ℝ)⁻¹ ^ i.val| =
        (2 : ℝ)⁻¹ ^ i.val - (2 : ℝ)⁻¹ ^ j₀.val := by
      have hle : (2 : ℝ)⁻¹ ^ j₀.val ≤ (2 : ℝ)⁻¹ ^ i.val := inv_two_pow_anti hij₀
      rw [abs_of_nonpos (by linarith)]; ring
    have habs_lt : |(2 : ℝ)⁻¹ ^ j₀.val - (2 : ℝ)⁻¹ ^ i.val| <
        |(2 : ℝ)⁻¹ ^ j.val - (2 : ℝ)⁻¹ ^ i.val| := by
      rw [habs_j0]
      by_cases hji : j < i
      · have hle : j.val + 1 ≤ i.val := hji
        have hpow : (2 : ℝ)⁻¹ ^ i.val ≤ (2 : ℝ)⁻¹ ^ (j.val + 1) := inv_two_pow_anti hle
        have h2 : 2 * (2 : ℝ)⁻¹ ^ i.val ≤ (2 : ℝ)⁻¹ ^ j.val := by
          rw [pow_succ] at hpow; linarith
        have hpos_i : (0 : ℝ) < (2 : ℝ)⁻¹ ^ i.val := inv_two_pow_pos _
        have hpos_j0 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ j₀.val := inv_two_pow_pos _
        rw [abs_of_nonneg (by linarith)]
        linarith
      · have hij : i ≤ j := not_lt.mp hji
        have hj0j : j₀ < j := by
          by_contra hle
          rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hlt
          · exact hj rfl
          · have h1 := hmin j hij hlt
            linarith
        have hlt_pow : (2 : ℝ)⁻¹ ^ j.val < (2 : ℝ)⁻¹ ^ j₀.val := inv_two_pow_strictAnti hj0j
        have hle_i : (2 : ℝ)⁻¹ ^ j.val ≤ (2 : ℝ)⁻¹ ^ i.val := inv_two_pow_anti hij
        rw [abs_of_nonpos (by linarith)]
        linarith
    exact cos_uhatAngle_strict_of_abs_lt habs_lt
  · rw [hbj1, mul_one]
    have hle := Real.cos_le_one (uhatAngle i.val - uhatAngle j.val)
    have hge := Real.neg_one_le_cos (uhatAngle i.val - uhatAngle j₀.val)
    linarith

/-- Logical characterization of `φ U ψ` via the first position `j₀ ≥ i` where `χ' = (φ ∧ ¬ψ)'`
(zeroed at `n - 1`) vanishes. -/
theorem until_iff_at_first_zero {n : ℕ} (P Q : Fin n → Prop)
    (i j₀ : Fin n) (hij₀ : i ≤ j₀)
    (h0 : ¬ (j₀.val + 1 < n ∧ P j₀ ∧ ¬ Q j₀))
    (hmin : ∀ k : Fin n, i ≤ k → k < j₀ → k.val + 1 < n ∧ P k ∧ ¬ Q k) :
    (∃ j : Fin n, i ≤ j ∧ Q j ∧ ∀ k : Fin n, i ≤ k → k < j → P k) ↔ Q j₀ := by
  constructor
  · rintro ⟨j, hij, hQj, hall⟩
    have hle : j₀ ≤ j := by
      by_contra hgt
      have hjlt : j < j₀ := not_le.mp hgt
      exact (hmin j hij hjlt).2.2 hQj
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact hQj
    · have hj0_lt : j₀.val + 1 < n := by
        have h1 : j₀.val < j.val := hlt
        have h2 : j.val < n := j.isLt
        omega
      have hPj0 : P j₀ := hall j₀ hij₀ hlt
      by_contra hnotQ
      exact h0 ⟨hj0_lt, hPj0, hnotQ⟩
  · intro hQj0
    exact ⟨j₀, hij₀, hQj0, fun k hik hkj ↦ (hmin k hik hkj).2.1⟩

/-- Existence of the unique minimal `j₀ ≥ i` where a binary vector `b` vanishing at `n - 1`
equals `0`. -/
theorem exists_min_zero_ge {n : ℕ} (hn : 0 < n) (b : Fin n → ℝ) (hb : ∀ k, b k = 0 ∨ b k = 1)
    (hlast : b ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = 0) (i : Fin n) :
    ∃ j₀ : Fin n, i ≤ j₀ ∧ b j₀ = 0 ∧ ∀ k : Fin n, i ≤ k → k < j₀ → b k = 1 := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ i ≤ k ∧ b k = 0
  have hS : S.Nonempty := by
    refine ⟨⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hlast⟩⟩
    exact Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt)
  let j₀ := S.min' hS
  have hj₀_mem : j₀ ∈ S := Finset.min'_mem S hS
  obtain ⟨_, hij₀, hbj₀⟩ := Finset.mem_filter.mp hj₀_mem
  refine ⟨j₀, hij₀, hbj₀, fun k hik hkj ↦ ?_⟩
  rcases hb k with hk0 | hk1
  · exfalso
    have hk_mem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik, hk0⟩
    exact not_lt_of_ge (Finset.min'_le S k hk_mem) hkj
  · exact hk1

/-! ### 2. State-Threading UHAT Combinators -/

/-- Select coordinates `sel : Fin e → Fin d` via a linear map `ℝ^d →ᵃ[ℝ] ℝ^e`. -/
noncomputable def selectAffine {d e : ℕ} (sel : Fin e → Fin d) :
    EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin e) :=
  mkAffineMap (fun j k ↦ if k = sel j then 1 else 0) (fun _ ↦ 0)

/-- Coordinate evaluation of `selectAffine`. -/
@[simp]
theorem selectAffine_apply {d e : ℕ} (sel : Fin e → Fin d) (v : EuclideanSpace ℝ (Fin d))
    (j : Fin e) : selectAffine sel v j = v (sel j) := by
  simp [selectAffine]

/-- Apply a `k`-input, `1`-output UHAT gadget `G` to selected coordinates `sel : Fin k → Fin d`,
preserving all `d` existing coordinates and appending the output bit as coordinate `d`. -/
private noncomputable def applyGadgetUHAT {d k : ℕ} (sel : Fin k → Fin d) (G : UHAT k 1) :
    UHAT d (d + 1) :=
  let prep : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (k + d)) :=
    selectAffine (Fin.addCases sel id)
  let post : EuclideanSpace ℝ (Fin (1 + d)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    selectAffine (Fin.addCases (fun i : Fin d ↦ Fin.natAdd 1 i) (fun j : Fin 1 ↦ Fin.castAdd d j))
  (UHAT.ofAffine prep).comp ((G.extendRight d).comp (UHAT.ofAffine post))

/-- Evaluation of `applyGadgetUHAT` preserves the first `d` coordinates and places `G`'s output in
coordinate `d`. -/
private theorem eval_applyGadgetUHAT {d k n : ℕ} (hn : 0 < n) (sel : Fin k → Fin d) (G : UHAT k 1)
    (v : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    eTake ((applyGadgetUHAT sel G).eval hn v i) = v i ∧
    (applyGadgetUHAT sel G).eval hn v i ⟨d, Nat.lt_succ_self d⟩ =
      G.eval hn (fun j ↦ eVec fun r ↦ v j (sel r)) i 0 := by
  let prep : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (k + d)) :=
    selectAffine (Fin.addCases sel id)
  have hprep : (UHAT.ofAffine prep).eval hn v =
      fun j ↦ eAppend (eVec fun r ↦ v j (sel r)) (v j) := by
    funext j
    apply eVec_ext
    intro m
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) m
    · simp [prep]
    · simp [prep]
  have hext := UHAT.eval_extendRight hn d G (fun j ↦ eVec fun r ↦ v j (sel r)) v
  have hcoord : ∀ j : Fin (d + 1),
      (applyGadgetUHAT sel G).eval hn v i j =
        Fin.addCases (fun a : Fin d ↦ v i a)
          (fun b : Fin 1 ↦ G.eval hn (fun r ↦ eVec fun s ↦ v r (sel s)) i b) j := by
    intro j
    simp only [applyGadgetUHAT, UHAT.eval_comp]
    rw [hprep, hext]
    simp only [UHAT.eval_ofAffine, selectAffine_apply]
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
    · simp
    · simp
  constructor
  · apply eVec_ext
    intro a
    rw [eTake_apply, hcoord (Fin.castAdd 1 a)]
    simp
  · have hlast : (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)) = Fin.natAdd d (0 : Fin 1) := by
      ext; simp
    rw [hlast, hcoord (Fin.natAdd d 0)]
    simp

/-- Run a base-preserving encoder `T : UHAT d₀ (d₀ + 1)` on the first `d₀` coordinates of `ℝ^(d₀+r)`
while keeping all `r` extra coordinates intact and appending the new output at index `d₀ + r`. -/
private noncomputable def runSubUHAT {d₀ r : ℕ} (T : UHAT d₀ (d₀ + 1)) :
    UHAT (d₀ + r) (d₀ + r + 1) :=
  let perm : EuclideanSpace ℝ (Fin (d₀ + 1 + r)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d₀ + r + 1)) :=
    selectAffine fun k ↦
      if h : k.val < d₀ then ⟨k.val, by omega⟩
      else if h2 : k.val < d₀ + r then ⟨k.val + 1, by omega⟩
      else ⟨d₀, by omega⟩
  (T.extendRight r).comp (UHAT.ofAffine perm)

/-- Evaluation of `runSubUHAT`: preserves coordinates `< d₀ + r` (given `T` preserves `< d₀`) and
writes `T`'s output at index `d₀ + r`. -/
private theorem eval_runSubUHAT {d₀ r n : ℕ} (hn : 0 < n) (T : UHAT d₀ (d₀ + 1))
    (x : Fin n → EuclideanSpace ℝ (Fin d₀)) (y : Fin n → EuclideanSpace ℝ (Fin r))
    (hpres : ∀ j, eTake (T.eval hn x j) = x j) (i : Fin n) :
    eTake ((runSubUHAT T).eval hn (fun j ↦ eAppend (x j) (y j)) i) = eAppend (x i) (y i) ∧
    (runSubUHAT T).eval hn (fun j ↦ eAppend (x j) (y j)) i ⟨d₀ + r, Nat.lt_succ_self _⟩ =
      T.eval hn x i ⟨d₀, Nat.lt_succ_self _⟩ := by
  have hext := UHAT.eval_extendRight hn r T x y
  constructor
  · apply eVec_ext
    intro m
    simp only [runSubUHAT, UHAT.eval_comp, hext, UHAT.eval_ofAffine, eTake_apply,
      selectAffine_apply]
    have hlt : m.val < d₀ + r := m.isLt
    by_cases h1 : m.val < d₀
    · simp only [Fin.val_castAdd, h1, ↓reduceDIte]
      have hcast : (⟨m.val, by omega⟩ : Fin (d₀ + 1 + r)) =
          Fin.castAdd r (Fin.castAdd 1 ⟨m.val, h1⟩) := by ext; simp
      rw [hcast, eAppend_castAdd]
      have htake := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin d₀) ↦ (v : Fin d₀ → ℝ))
        (hpres i)) ⟨m.val, h1⟩
      have hleft : eAppend (x i) (y i) m = x i ⟨m.val, h1⟩ := by
        have hm : m = Fin.castAdd r ⟨m.val, h1⟩ := by ext; simp
        conv_lhs => rw [hm]
        rw [eAppend_castAdd]
      rw [hleft]
      simpa [eTake_apply] using htake
    · simp only [Fin.val_castAdd, h1, ↓reduceDIte, hlt]
      have hcast : (⟨m.val + 1, by omega⟩ : Fin (d₀ + 1 + r)) =
          Fin.natAdd (d₀ + 1) ⟨m.val - d₀, by omega⟩ := by ext; dsimp; omega
      rw [hcast, eAppend_natAdd]
      have hm : m = Fin.natAdd d₀ ⟨m.val - d₀, by omega⟩ := by ext; dsimp; omega
      conv_rhs => rw [hm]
      rw [eAppend_natAdd]
  · simp only [runSubUHAT, UHAT.eval_comp, hext, UHAT.eval_ofAffine, selectAffine_apply]
    have hnot1 : ¬ d₀ + r < d₀ := by omega
    have hnot2 : ¬ d₀ + r < d₀ + r := lt_irrefl _
    simp only [hnot1, hnot2, ↓reduceDIte]
    have hcast : (⟨d₀, by omega⟩ : Fin (d₀ + 1 + r)) =
        Fin.castAdd r ⟨d₀, Nat.lt_succ_self d₀⟩ := by ext; simp
    rw [hcast, eAppend_castAdd]

/-- Project `ℝ^(d₀ + k)` to `ℝ^(d₀ + 1)` keeping the first `d₀` coordinates and a chosen output
coordinate `outIdx : Fin (d₀ + k)`. -/
noncomputable def keepBaseAndCoord {d₀ k : ℕ} (outIdx : Fin (d₀ + k)) :
    EuclideanSpace ℝ (Fin (d₀ + k)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d₀ + 1)) :=
  selectAffine fun j ↦ if h : j.val < d₀ then ⟨j.val, by omega⟩ else outIdx

/-- Coordinate evaluation of `keepBaseAndCoord`. -/
private theorem keepBaseAndCoord_spec {d₀ k : ℕ} (outIdx : Fin (d₀ + k))
    (v : EuclideanSpace ℝ (Fin (d₀ + k))) :
    eTake (keepBaseAndCoord outIdx v) = eTake v ∧
    keepBaseAndCoord outIdx v ⟨d₀, Nat.lt_succ_self d₀⟩ = v outIdx := by
  constructor
  · apply eVec_ext
    intro a
    simp only [keepBaseAndCoord, eTake_apply, selectAffine_apply, Fin.val_castAdd, a.isLt,
      ↓reduceDIte]
    rfl
  · simp [keepBaseAndCoord]

/-! ### 3. Base Encoding and Attention Layers for `X` and `U` -/

/-- Collect all `UnaryNumPred`s occurring in an `LTLMon` formula. -/
private def ltlPreds {α : Type*} : LTLMon α → List UnaryNumPred
  | .letter _ => []
  | .numPred Θ => [Θ]
  | .bot => []
  | .not φ => ltlPreds φ
  | .or φ ψ => ltlPreds φ ++ ltlPreds ψ
  | .next φ => ltlPreds φ
  | .untilOp φ ψ => ltlPreds φ ++ ltlPreds ψ

/-- Token embedding `f : α → ℝ^(5 + m + p)` placing one-hot letter indicators at `5 + eα a`. -/
private noncomputable def uhatTokenEmb {α : Type*} {m : ℕ} (eα : α ≃ Fin m) (p : ℕ) (a : α) :
    EuclideanSpace ℝ (Fin (5 + m + p)) :=
  eVec fun k ↦ if k.val = 5 + (eα a).val then 1 else 0

/-- Positional encoding `p(i, n) ∈ ℝ^(5 + m + p)` storing `(i, 1/(i+1), (-1)^i, cos α_i, sin α_i)`
in coordinates `0..4` and `θ_n(i)` for each `Θ ∈ Ps` in coordinates `5 + m .. 5 + m + p - 1`. -/
private noncomputable def uhatPosEnc (m : ℕ) (Ps : List UnaryNumPred) (i n : ℕ) :
    EuclideanSpace ℝ (Fin (5 + m + Ps.length)) :=
  eVec fun k ↦
    if k.val = 0 then (i : ℝ)
    else if k.val = 1 then 1 / ((i : ℝ) + 1)
    else if k.val = 2 then (-1 : ℝ) ^ i
    else if k.val = 3 then Real.cos (uhatAngle i)
    else if k.val = 4 then Real.sin (uhatAngle i)
    else if h : 5 + m ≤ k.val then
      if hn : 0 < n ∧ i ≤ n then
        if Ps[k.val - (5 + m)]'(by have := k.isLt; omega) |>.eval n hn.1 ⟨i, by omega⟩
        then 1 else 0
      else 0
    else 0

/-- Base input vector sequence `v_i = f(w_i) + p(i, |w|)`. -/
private noncomputable def uhatBaseSeq {α : Type*} {m : ℕ} (eα : α ≃ Fin m) (Ps : List UnaryNumPred)
    (w : List α) (i : Fin w.length) : EuclideanSpace ℝ (Fin (5 + m + Ps.length)) :=
  uhatTokenEmb eα Ps.length w[i] + uhatPosEnc m Ps i.val w.length

/-- Coordinate specification of `uhatBaseSeq`. -/
private theorem uhatBaseSeq_pos {α : Type*} {m : ℕ} (eα : α ≃ Fin m) (Ps : List UnaryNumPred)
    (w : List α) (i : Fin w.length) :
    uhatBaseSeq eα Ps w i ⟨0, by omega⟩ = (i.val : ℝ) ∧
    uhatBaseSeq eα Ps w i ⟨1, by omega⟩ = 1 / ((i.val : ℝ) + 1) ∧
    uhatBaseSeq eα Ps w i ⟨2, by omega⟩ = (-1 : ℝ) ^ i.val ∧
    uhatBaseSeq eα Ps w i ⟨3, by omega⟩ = Real.cos (uhatAngle i.val) ∧
    uhatBaseSeq eα Ps w i ⟨4, by omega⟩ = Real.sin (uhatAngle i.val) := by
  have h0 : 0 ≠ 5 + (eα w[i.val]).val := by omega
  have h1 : 1 ≠ 5 + (eα w[i.val]).val := by omega
  have h2 : 2 ≠ 5 + (eα w[i.val]).val := by omega
  have h3 : 3 ≠ 5 + (eα w[i.val]).val := by omega
  have h4 : 4 ≠ 5 + (eα w[i.val]).val := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [uhatBaseSeq, uhatTokenEmb, uhatPosEnc, h0]
  · simp [uhatBaseSeq, uhatTokenEmb, uhatPosEnc, h1]
  · simp [uhatBaseSeq, uhatTokenEmb, uhatPosEnc, h2]
  · simp [uhatBaseSeq, uhatTokenEmb, uhatPosEnc, h3]
  · simp [uhatBaseSeq, uhatTokenEmb, uhatPosEnc, h4]

private theorem uhatBaseSeq_letter {α : Type*} [DecidableEq α] {m : ℕ} (eα : α ≃ Fin m)
    (Ps : List UnaryNumPred) (w : List α) (i : Fin w.length) (a : α) :
    uhatBaseSeq eα Ps w i ⟨5 + (eα a).val, by have := (eα a).isLt; omega⟩ =
      if w[i] = a then 1 else 0 := by
  have hlt : 5 + (eα a).val < 5 + m := by have := (eα a).isLt; omega
  have hpos0 : uhatPosEnc m Ps i.val w.length ⟨5 + (eα a).val, by omega⟩ = 0 := by
    simp only [uhatPosEnc, eVec_apply, show 5 + (eα a).val ≠ 0 by omega,
      show 5 + (eα a).val ≠ 1 by omega, show 5 + (eα a).val ≠ 2 by omega,
      show 5 + (eα a).val ≠ 3 by omega, show 5 + (eα a).val ≠ 4 by omega,
      show ¬ (5 + m ≤ 5 + (eα a).val) by omega, ↓reduceIte, ↓reduceDIte]
  simp only [uhatBaseSeq, PiLp.add_apply, hpos0, add_zero, uhatTokenEmb, eVec_apply]
  have heq : 5 + (eα a).val = 5 + (eα w[i]).val ↔ w[i] = a := by
    constructor
    · intro h; exact (eα.injective (Fin.ext (by omega))).symm
    · intro h; rw [h]
  by_cases h : w[i] = a
  · have h1 := heq.mpr h
    simp only [h1, h, ↓reduceIte]
  · have h1 : 5 + (eα a).val ≠ 5 + (eα w[i]).val := mt heq.mp h
    simp only [h1, h, ↓reduceIte]

private theorem uhatBaseSeq_pred {α : Type*} {m : ℕ} (eα : α ≃ Fin m) (Ps : List UnaryNumPred)
    (w : List α) (hw : w ≠ []) (i : Fin w.length) (r : Fin Ps.length) :
    uhatBaseSeq eα Ps w i ⟨5 + m + r.val, by omega⟩ =
      if Ps[r].eval w.length (List.length_pos_of_ne_nil hw) i.castSucc = true then 1 else 0 := by
  have htok0 : uhatTokenEmb eα Ps.length w[i] ⟨5 + m + r.val, by omega⟩ = 0 := by
    have hlt := (eα w[i]).isLt
    simp only [uhatTokenEmb, eVec_apply, show 5 + m + r.val ≠ 5 + (eα w[i]).val by omega,
      ↓reduceIte]
  simp only [uhatBaseSeq, PiLp.add_apply, htok0, zero_add, uhatPosEnc, eVec_apply]
  have h1 : 5 + m + r.val ≠ 0 := by omega
  have h2 : 5 + m + r.val ≠ 1 := by omega
  have h3 : 5 + m + r.val ≠ 2 := by omega
  have h4 : 5 + m + r.val ≠ 3 := by omega
  have h5 : 5 + m + r.val ≠ 4 := by omega
  have h6 : 5 + m ≤ 5 + m + r.val := by omega
  have hn : 0 < w.length ∧ i.val ≤ w.length :=
    ⟨List.length_pos_of_ne_nil hw, Nat.le_of_lt i.isLt⟩
  simp only [h1, h2, h3, h4, h5, h6, hn, ↓reduceIte, ↓reduceDIte, and_self]
  have hsub : 5 + m + r.val - (5 + m) = r.val := by omega
  simp only [hsub]
  rfl

/-- Standard UHAT layer computing `j ↦ i + 1` attention shift on `ℝ^(d₀ + 1)` (`d₀ ≥ 5`): preserves
the first `d₀` coordinates and reads coordinate `d₀` from position `argmaxMin` (which is `i + 1`
for every `i < n - 1`). -/
private noncomputable def nextShiftLayerUHAT (d₀ : ℕ) :
    UHATLayer (d₀ + 1) (d₀ + 1) :=
  let A : EuclideanSpace ℝ (Fin (d₀ + 1)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d₀ + 1)) :=
    mkAffineMap (fun r c ↦
      if r.val = 0 ∧ c.val = 3 then 1
      else if r.val = 1 ∧ c.val = 4 then 1
      else if r.val = 2 ∧ c.val = 2 then -10
      else 0) (fun _ ↦ 0)
  let B : EuclideanSpace ℝ (Fin (d₀ + 1)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d₀ + 1)) :=
    mkAffineMap (fun r c ↦
      if r.val = 0 ∧ c.val = 3 then 1
      else if r.val = 1 ∧ c.val = 4 then 1
      else if r.val = 2 ∧ c.val = 2 then 1
      else 0) (fun _ ↦ 0)
  let C : (EuclideanSpace ℝ (Fin (d₀ + 1)) × EuclideanSpace ℝ (Fin (d₀ + 1))) →ᵃ[ℝ]
      EuclideanSpace ℝ (Fin (d₀ + 1)) :=
    mkPairAffineMap
      (fun r c ↦ if r.val < d₀ ∧ r = c then 1 else 0)
      (fun r c ↦ if r.val = d₀ ∧ c.val = d₀ then 1 else 0)
      (fun _ ↦ 0)
  .standard A B C

/-- Inner-product score of `nextShiftLayerUHAT`. -/
private theorem nextShift_score {d₀ : ℕ} (hd₀ : 5 ≤ d₀)
    (vi vj : EuclideanSpace ℝ (Fin (d₀ + 1))) (i j : ℕ)
    (hi2 : vi ⟨2, by omega⟩ = (-1 : ℝ) ^ i) (hi3 : vi ⟨3, by omega⟩ = Real.cos (uhatAngle i))
    (hi4 : vi ⟨4, by omega⟩ = Real.sin (uhatAngle i))
    (hj2 : vj ⟨2, by omega⟩ = (-1 : ℝ) ^ j) (hj3 : vj ⟨3, by omega⟩ = Real.cos (uhatAngle j))
    (hj4 : vj ⟨4, by omega⟩ = Real.sin (uhatAngle j)) :
    let A := mkAffineMap (d := d₀ + 1) (e := d₀ + 1) (fun r c ↦
      if r.val = 0 ∧ c.val = 3 then 1
      else if r.val = 1 ∧ c.val = 4 then 1
      else if r.val = 2 ∧ c.val = 2 then -10
      else 0) (fun _ ↦ 0)
    let B := mkAffineMap (d := d₀ + 1) (e := d₀ + 1) (fun r c ↦
      if r.val = 0 ∧ c.val = 3 then 1
      else if r.val = 1 ∧ c.val = 4 then 1
      else if r.val = 2 ∧ c.val = 2 then 1
      else 0) (fun _ ↦ 0)
    inner ℝ (A vi) (B vj) =
      Real.cos (uhatAngle i - uhatAngle j) + (-1 : ℝ) ^ (i + j + 1) * 10 := by
  intro A B
  have hA : ∀ r : Fin (d₀ + 1), A vi r =
      if r.val = 0 then Real.cos (uhatAngle i)
      else if r.val = 1 then Real.sin (uhatAngle i)
      else if r.val = 2 then -10 * (-1 : ℝ) ^ i
      else 0 := by
    intro r
    dsimp only [A]
    rw [mkAffineMap_apply, add_zero]
    by_cases hr0 : r.val = 0
    · simp only [hr0, ↓reduceIte, true_and]
      rw [Finset.sum_eq_single ⟨3, by omega⟩]
      · simp [hi3]
      · intro c _ hc; have hne : c.val ≠ 3 := fun h ↦ hc (Fin.ext h); simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases hr1 : r.val = 1
      · simp only [hr1, ↓reduceIte, one_ne_zero, false_and, true_and]
        rw [Finset.sum_eq_single ⟨4, by omega⟩]
        · simp [hi4]
        · intro c _ hc; have hne : c.val ≠ 4 := fun h ↦ hc (Fin.ext h); simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · by_cases hr2 : r.val = 2
        · simp only [hr2, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, false_and, true_and]
          rw [Finset.sum_eq_single ⟨2, by omega⟩]
          · simp [hi2]
          · intro c _ hc; have hne : c.val ≠ 2 := fun h ↦ hc (Fin.ext h); simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hr0, hr1, hr2, ↓reduceIte, false_and, zero_mul, Finset.sum_const_zero]
  have hB : ∀ r : Fin (d₀ + 1), B vj r =
      if r.val = 0 then Real.cos (uhatAngle j)
      else if r.val = 1 then Real.sin (uhatAngle j)
      else if r.val = 2 then (-1 : ℝ) ^ j
      else 0 := by
    intro r
    dsimp only [B]
    rw [mkAffineMap_apply, add_zero]
    by_cases hr0 : r.val = 0
    · simp only [hr0, ↓reduceIte, true_and]
      rw [Finset.sum_eq_single ⟨3, by omega⟩]
      · simp [hj3]
      · intro c _ hc; have hne : c.val ≠ 3 := fun h ↦ hc (Fin.ext h); simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases hr1 : r.val = 1
      · simp only [hr1, ↓reduceIte, one_ne_zero, false_and, true_and]
        rw [Finset.sum_eq_single ⟨4, by omega⟩]
        · simp [hj4]
        · intro c _ hc; have hne : c.val ≠ 4 := fun h ↦ hc (Fin.ext h); simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · by_cases hr2 : r.val = 2
        · simp only [hr2, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, false_and, true_and]
          rw [Finset.sum_eq_single ⟨2, by omega⟩]
          · simp [hj2]
          · intro c _ hc; have hne : c.val ≠ 2 := fun h ↦ hc (Fin.ext h); simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hr0, hr1, hr2, ↓reduceIte, false_and, zero_mul, Finset.sum_const_zero]
  rw [inner_eq_sum]
  have hsum : ∑ r : Fin (d₀ + 1), A vi r * B vj r =
      ∑ r ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin (d₀ + 1))),
        A vi r * B vj r := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_).symm
    have h0 : r.val ≠ 0 := fun h ↦
      hr (by simp only [Finset.mem_insert, Finset.mem_singleton]; left; exact Fin.ext h)
    have h1 : r.val ≠ 1 := fun h ↦
      hr (by simp only [Finset.mem_insert, Finset.mem_singleton]; right; left; exact Fin.ext h)
    have h2 : r.val ≠ 2 := fun h ↦
      hr (by simp only [Finset.mem_insert, Finset.mem_singleton]; right; right; exact Fin.ext h)
    rw [hA r]; simp [h0, h1, h2]
  rw [hsum]
  rw [Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_insert (by simp [Fin.ext_iff]),
    Finset.sum_singleton, hA, hA, hA, hB, hB, hB]
  simp only [↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
  rw [Real.cos_sub, pow_add, pow_add, pow_one]
  ring

/-- Evaluation of `nextShiftLayerUHAT`. -/
private theorem eval_nextShiftLayerUHAT {d₀ n : ℕ} (hd₀ : 5 ≤ d₀) (hn : 0 < n)
    (v : Fin n → EuclideanSpace ℝ (Fin (d₀ + 1)))
    (h2 : ∀ j : Fin n, v j ⟨2, by omega⟩ = (-1 : ℝ) ^ j.val)
    (h3 : ∀ j : Fin n, v j ⟨3, by omega⟩ = Real.cos (uhatAngle j.val))
    (h4 : ∀ j : Fin n, v j ⟨4, by omega⟩ = Real.sin (uhatAngle j.val)) (i : Fin n) :
    eTake ((nextShiftLayerUHAT d₀).eval hn v i) = eTake (v i) ∧
    (∀ hi : i.val + 1 < n,
      (nextShiftLayerUHAT d₀).eval hn v i ⟨d₀, Nat.lt_succ_self d₀⟩ =
        v ⟨i.val + 1, hi⟩ ⟨d₀, Nat.lt_succ_self d₀⟩) ∧
    ∃ jstar : Fin n,
      (nextShiftLayerUHAT d₀).eval hn v i ⟨d₀, Nat.lt_succ_self d₀⟩ =
        v jstar ⟨d₀, Nat.lt_succ_self d₀⟩ := by
  rw [nextShiftLayerUHAT, UHATLayer.eval_standard]
  set jstar := argmaxMin hn fun j ↦
    inner ℝ
      (mkAffineMap (d := d₀ + 1) (e := d₀ + 1) (fun r c ↦
        if r.val = 0 ∧ c.val = 3 then 1
        else if r.val = 1 ∧ c.val = 4 then 1
        else if r.val = 2 ∧ c.val = 2 then -10
        else 0) (fun _ ↦ 0) (v i))
      (mkAffineMap (d := d₀ + 1) (e := d₀ + 1) (fun r c ↦
        if r.val = 0 ∧ c.val = 3 then 1
        else if r.val = 1 ∧ c.val = 4 then 1
        else if r.val = 2 ∧ c.val = 2 then 1
        else 0) (fun _ ↦ 0) (v j))
  have hout_last :
      (mkPairAffineMap (d := d₀ + 1) (e := d₀ + 1)
        (fun r c ↦ if r.val < d₀ ∧ r = c then 1 else 0)
        (fun r c ↦ if r.val = d₀ ∧ c.val = d₀ then 1 else 0)
        (fun _ ↦ 0) (v i, v jstar)) ⟨d₀, Nat.lt_succ_self d₀⟩ =
      v jstar ⟨d₀, Nat.lt_succ_self d₀⟩ := by
    rw [mkPairAffineMap_apply, add_zero]
    have hsum1 : ∑ c : Fin (d₀ + 1),
        (if d₀ < d₀ ∧ (⟨d₀, Nat.lt_succ_self d₀⟩ : Fin (d₀ + 1)) = c then (1 : ℝ) else 0) *
          v i c = 0 := by simp
    have hsum2 : ∑ c : Fin (d₀ + 1),
        (if d₀ = d₀ ∧ c.val = d₀ then (1 : ℝ) else 0) * v jstar c =
        v jstar ⟨d₀, Nat.lt_succ_self d₀⟩ := by
      rw [Finset.sum_eq_single ⟨d₀, Nat.lt_succ_self d₀⟩]
      · simp
      · intro c _ hc; have hne : c.val ≠ d₀ := fun h ↦ hc (Fin.ext h); simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum1, hsum2, zero_add]
  refine ⟨?_, fun hi ↦ ?_, jstar, hout_last⟩
  · apply eVec_ext
    intro a
    rw [eTake_apply, eTake_apply, mkPairAffineMap_apply, add_zero]
    have hne : a.val ≠ d₀ := Nat.ne_of_lt a.isLt
    have hsum2 : ∑ c : Fin (d₀ + 1),
        (if (Fin.castAdd 1 a).val = d₀ ∧ c.val = d₀ then (1 : ℝ) else 0) * v jstar c = 0 := by
      simp [hne]
    rw [hsum2, add_zero, Finset.sum_eq_single (Fin.castAdd 1 a)]
    · simp
    · intro c _ hc; simp [Ne.symm hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have harg : jstar = ⟨i.val + 1, hi⟩ := by
      apply argmaxMin_eq_of_strict hn
      intro j hj
      rw [nextShift_score hd₀ (v i) (v j) i.val j.val (h2 i) (h3 i) (h4 i) (h2 j) (h3 j) (h4 j),
        nextShift_score hd₀ (v i) (v ⟨i.val + 1, hi⟩) i.val (i.val + 1)
          (h2 i) (h3 i) (h4 i) (h2 _) (h3 _) (h4 _)]
      exact nextScore_strict_max i j hi hj
    rw [hout_last, harg]

/-- Standard UHAT layer for `φ U ψ` on `ℝ^(d₀ + 4)` (`d₀ ≥ 5`): coordinate `d₀ + 1` holds `b_ψ`,
coordinate `d₀ + 3` holds `b_χ' ∈ {0, 1}` (with `b_χ'(n-1) = 0`). Attends uniquely to
`j₀ = min{j ≥ i | b_χ'(j) = 0}`, preserves base coords `0..d₀-1`, and writes `b_ψ(j₀)` to
coordinate `d₀`. -/
private noncomputable def untilAttnLayerUHAT (d₀ : ℕ) :
    UHATLayer (d₀ + 4) (d₀ + 1) :=
  let A : EuclideanSpace ℝ (Fin (d₀ + 4)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d₀ + 4)) :=
    mkAffineMap (fun r c ↦
      if r.val = 0 ∧ c.val = 3 then 1
      else if r.val = 1 ∧ c.val = 4 then 1
      else 0) (fun r ↦ if r.val = 2 then 1 else 0)
  let B : EuclideanSpace ℝ (Fin (d₀ + 4)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d₀ + 4)) :=
    mkAffineMap (fun r c ↦
      if r.val = 0 ∧ c.val = 3 then 1
      else if r.val = 1 ∧ c.val = 4 then 1
      else if r.val = 2 ∧ c.val = d₀ + 3 then -10
      else 0) (fun _ ↦ 0)
  let C : (EuclideanSpace ℝ (Fin (d₀ + 4)) × EuclideanSpace ℝ (Fin (d₀ + 4))) →ᵃ[ℝ]
      EuclideanSpace ℝ (Fin (d₀ + 1)) :=
    mkPairAffineMap
      (fun r c ↦ if r.val < d₀ ∧ r.val = c.val then 1 else 0)
      (fun r c ↦ if r.val = d₀ ∧ c.val = d₀ + 1 then 1 else 0)
      (fun _ ↦ 0)
  .standard A B C

/-- Inner-product score of `untilAttnLayerUHAT`. -/
private theorem untilAttn_score {d₀ : ℕ} (hd₀ : 5 ≤ d₀)
    (vi vj : EuclideanSpace ℝ (Fin (d₀ + 4))) (i j : ℕ)
    (hi3 : vi ⟨3, by omega⟩ = Real.cos (uhatAngle i))
    (hi4 : vi ⟨4, by omega⟩ = Real.sin (uhatAngle i))
    (hj3 : vj ⟨3, by omega⟩ = Real.cos (uhatAngle j))
    (hj4 : vj ⟨4, by omega⟩ = Real.sin (uhatAngle j)) :
    let A := mkAffineMap (d := d₀ + 4) (e := d₀ + 4) (fun r c ↦
      if r.val = 0 ∧ c.val = 3 then 1
      else if r.val = 1 ∧ c.val = 4 then 1
      else 0) (fun r ↦ if r.val = 2 then 1 else 0)
    let B := mkAffineMap (d := d₀ + 4) (e := d₀ + 4) (fun r c ↦
      if r.val = 0 ∧ c.val = 3 then 1
      else if r.val = 1 ∧ c.val = 4 then 1
      else if r.val = 2 ∧ c.val = d₀ + 3 then -10
      else 0) (fun _ ↦ 0)
    inner ℝ (A vi) (B vj) =
      Real.cos (uhatAngle i - uhatAngle j) - 10 * vj ⟨d₀ + 3, by omega⟩ := by
  intro A B
  have hA : ∀ r : Fin (d₀ + 4), A vi r =
      if r.val = 0 then Real.cos (uhatAngle i)
      else if r.val = 1 then Real.sin (uhatAngle i)
      else if r.val = 2 then 1
      else 0 := by
    intro r
    dsimp only [A]
    rw [mkAffineMap_apply]
    by_cases hr0 : r.val = 0
    · simp only [hr0, ↓reduceIte, true_and, OfNat.zero_ne_ofNat, add_zero]
      rw [Finset.sum_eq_single ⟨3, by omega⟩]
      · simp [hi3]
      · intro c _ hc; have hne : c.val ≠ 3 := fun h ↦ hc (Fin.ext h); simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases hr1 : r.val = 1
      · simp only [hr1, ↓reduceIte, one_ne_zero, false_and, true_and, OfNat.one_ne_ofNat, add_zero]
        rw [Finset.sum_eq_single ⟨4, by omega⟩]
        · simp [hi4]
        · intro c _ hc; have hne : c.val ≠ 4 := fun h ↦ hc (Fin.ext h); simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · by_cases hr2 : r.val = 2
        · simp [hr2]
        · simp [hr0, hr1, hr2]
  have hB : ∀ r : Fin (d₀ + 4), B vj r =
      if r.val = 0 then Real.cos (uhatAngle j)
      else if r.val = 1 then Real.sin (uhatAngle j)
      else if r.val = 2 then -10 * vj ⟨d₀ + 3, by omega⟩
      else 0 := by
    intro r
    dsimp only [B]
    rw [mkAffineMap_apply, add_zero]
    by_cases hr0 : r.val = 0
    · simp only [hr0, ↓reduceIte, true_and]
      rw [Finset.sum_eq_single ⟨3, by omega⟩]
      · simp [hj3]
      · intro c _ hc; have hne : c.val ≠ 3 := fun h ↦ hc (Fin.ext h); simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases hr1 : r.val = 1
      · simp only [hr1, ↓reduceIte, one_ne_zero, false_and, true_and]
        rw [Finset.sum_eq_single ⟨4, by omega⟩]
        · simp [hj4]
        · intro c _ hc; have hne : c.val ≠ 4 := fun h ↦ hc (Fin.ext h); simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · by_cases hr2 : r.val = 2
        · simp only [hr2, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, false_and, true_and]
          rw [Finset.sum_eq_single ⟨d₀ + 3, by omega⟩]
          · simp
          · intro c _ hc; have hne : c.val ≠ d₀ + 3 := fun h ↦ hc (Fin.ext h); simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hr0, hr1, hr2, ↓reduceIte, false_and, zero_mul, Finset.sum_const_zero]
  rw [inner_eq_sum]
  have hsum : ∑ r : Fin (d₀ + 4), A vi r * B vj r =
      ∑ r ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin (d₀ + 4))),
        A vi r * B vj r := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_).symm
    have h0 : r.val ≠ 0 := fun h ↦
      hr (by simp only [Finset.mem_insert, Finset.mem_singleton]; left; exact Fin.ext h)
    have h1 : r.val ≠ 1 := fun h ↦
      hr (by simp only [Finset.mem_insert, Finset.mem_singleton]; right; left; exact Fin.ext h)
    have h2 : r.val ≠ 2 := fun h ↦
      hr (by simp only [Finset.mem_insert, Finset.mem_singleton]; right; right; exact Fin.ext h)
    rw [hA r]; simp [h0, h1, h2]
  rw [hsum]
  rw [Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_insert (by simp [Fin.ext_iff]),
    Finset.sum_singleton, hA, hA, hA, hB, hB, hB]
  simp only [↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
  rw [Real.cos_sub]
  ring

/-- Evaluation of `untilAttnLayerUHAT`. -/
private theorem eval_untilAttnLayerUHAT {d₀ n : ℕ} (hd₀ : 5 ≤ d₀) (hn : 0 < n)
    (v : Fin n → EuclideanSpace ℝ (Fin (d₀ + 4)))
    (h3 : ∀ j : Fin n, v j ⟨3, by omega⟩ = Real.cos (uhatAngle j.val))
    (h4 : ∀ j : Fin n, v j ⟨4, by omega⟩ = Real.sin (uhatAngle j.val))
    (hb : ∀ j : Fin n, v j ⟨d₀ + 3, by omega⟩ = 0 ∨ v j ⟨d₀ + 3, by omega⟩ = 1)
    (i j₀ : Fin n) (hij₀ : i ≤ j₀) (hb0 : v j₀ ⟨d₀ + 3, by omega⟩ = 0)
    (hmin : ∀ k : Fin n, i ≤ k → k < j₀ → v k ⟨d₀ + 3, by omega⟩ = 1) :
    eTake ((untilAttnLayerUHAT d₀).eval hn v i) = eTake (v i) ∧
    (untilAttnLayerUHAT d₀).eval hn v i ⟨d₀, Nat.lt_succ_self d₀⟩ =
      v j₀ ⟨d₀ + 1, by omega⟩ := by
  rw [untilAttnLayerUHAT, UHATLayer.eval_standard]
  have harg : argmaxMin hn (fun j ↦
      inner ℝ
        (mkAffineMap (d := d₀ + 4) (e := d₀ + 4) (fun r c ↦
          if r.val = 0 ∧ c.val = 3 then 1
          else if r.val = 1 ∧ c.val = 4 then 1
          else 0) (fun r ↦ if r.val = 2 then 1 else 0) (v i))
        (mkAffineMap (d := d₀ + 4) (e := d₀ + 4) (fun r c ↦
          if r.val = 0 ∧ c.val = 3 then 1
          else if r.val = 1 ∧ c.val = 4 then 1
          else if r.val = 2 ∧ c.val = d₀ + 3 then -10
          else 0) (fun _ ↦ 0) (v j))) = j₀ := by
    apply argmaxMin_eq_of_strict hn
    intro j hj
    rw [untilAttn_score hd₀ (v i) (v j) i.val j.val (h3 i) (h4 i) (h3 j) (h4 j),
      untilAttn_score hd₀ (v i) (v j₀) i.val j₀.val (h3 i) (h4 i) (h3 j₀) (h4 j₀)]
    exact untilScore_strict_max (fun k ↦ v k ⟨d₀ + 3, by omega⟩) hb i j₀ hij₀ hb0 hmin j hj
  rw [harg]
  constructor
  · apply eVec_ext
    intro a
    rw [eTake_apply, eTake_apply, mkPairAffineMap_apply, add_zero]
    have hne : a.val ≠ d₀ := Nat.ne_of_lt a.isLt
    have hsum2 : ∑ c : Fin (d₀ + 4),
        (if (Fin.castAdd 1 a).val = d₀ ∧ c.val = d₀ + 1 then (1 : ℝ) else 0) * v j₀ c = 0 := by
      simp [hne]
    rw [hsum2, add_zero, Finset.sum_eq_single (Fin.castAdd 4 a)]
    · simp
    · intro c _ hc
      have hne' : a.val ≠ c.val := fun h ↦ hc (Fin.ext (by simpa using h.symm))
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [mkPairAffineMap_apply, add_zero]
    have hsum1 : ∑ c : Fin (d₀ + 4),
        (if d₀ < d₀ ∧ d₀ = c.val then (1 : ℝ) else 0) * v i c = 0 := by simp
    have hsum2 : ∑ c : Fin (d₀ + 4),
        (if d₀ = d₀ ∧ c.val = d₀ + 1 then (1 : ℝ) else 0) * v j₀ c =
        v j₀ ⟨d₀ + 1, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨d₀ + 1, by omega⟩]
      · simp
      · intro c _ hc; have hne : c.val ≠ d₀ + 1 := fun h ↦ hc (Fin.ext h); simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum1, hsum2, zero_add]

/-! ### 4. Structural Induction for `LTL(Mon)` and Proposition 3 / Theorem 1 -/

/-- Classical `{0, 1}` indicator for an arbitrary proposition. -/
private noncomputable def uhatPropBit (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0

private theorem uhatPropBit_eq (P : Prop) [Decidable P] :
    uhatPropBit P = if P then 1 else 0 := by
  classical
  simp only [uhatPropBit]
  split_ifs <;> rfl

/-- Structural induction: every `LTLMon α` formula whose unary predicates lie in `Ps` is computed
position-wise by a base-preserving `UHAT d₀ (d₀ + 1)` on `uhatBaseSeq eα Ps w`. -/
private theorem ltlMon_uhat_poswise {α : Type*} {m : ℕ} (eα : α ≃ Fin m)
    (Ps : List UnaryNumPred) (φ : LTLMon α) (hPs : ∀ Θ ∈ ltlPreds φ, Θ ∈ Ps) :
    ∃ T : UHAT (5 + m + Ps.length) (5 + m + Ps.length + 1),
      ∀ (w : List α) (hw : w ≠ []) (i : Fin w.length),
        let hn := List.length_pos_of_ne_nil hw
        let v := uhatBaseSeq eα Ps w
        eTake (T.eval hn v i) = v i ∧
        T.eval hn v i ⟨5 + m + Ps.length, Nat.lt_succ_self _⟩ =
          uhatPropBit (LTLMon.Sat w hw i φ) := by
  classical
  simp only [uhatPropBit_eq]
  set d₀ := 5 + m + Ps.length
  have hd₀ : 5 ≤ d₀ := by omega
  induction φ with
  | letter a =>
    let idx : Fin d₀ := ⟨5 + (eα a).val, by have := (eα a).isLt; omega⟩
    let f : EuclideanSpace ℝ (Fin d₀) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d₀ + 1)) :=
      selectAffine fun j ↦ if h : j.val < d₀ then ⟨j.val, h⟩ else idx
    refine ⟨UHAT.ofAffine f, fun w hw i ↦ ⟨?_, ?_⟩⟩
    · apply eVec_ext
      intro k
      have hk : k.val < d₀ := k.isLt
      simp [f, eTake_apply, hk]
    · have hnot : ¬ (5 + m + Ps.length < d₀) := lt_irrefl _
      simp only [UHAT.eval_ofAffine, f, selectAffine_apply, hnot, ↓reduceDIte, idx,
        LTLMon.sat_letter]
      exact uhatBaseSeq_letter eα Ps w i a
  | numPred Θ =>
    have hmem : Θ ∈ Ps := hPs Θ (by simp [ltlPreds])
    obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hmem
    let idx : Fin d₀ := ⟨5 + m + r, by omega⟩
    let f : EuclideanSpace ℝ (Fin d₀) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d₀ + 1)) :=
      selectAffine fun j ↦ if h : j.val < d₀ then ⟨j.val, h⟩ else idx
    refine ⟨UHAT.ofAffine f, fun w hw i ↦ ⟨?_, ?_⟩⟩
    · apply eVec_ext
      intro k
      have hk : k.val < d₀ := k.isLt
      simp [f, eTake_apply, hk]
    · have hnot : ¬ (5 + m + Ps.length < d₀) := lt_irrefl _
      simp only [UHAT.eval_ofAffine, f, selectAffine_apply, hnot, ↓reduceDIte, idx,
        LTLMon.sat_numPred]
      have hpred := uhatBaseSeq_pred eα Ps w hw i ⟨r, hr⟩
      simpa [hget] using hpred
  | bot =>
    let f : EuclideanSpace ℝ (Fin d₀) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d₀ + 1)) :=
      mkAffineMap (fun r c ↦ if r.val < d₀ ∧ r.val = c.val then 1 else 0) (fun _ ↦ 0)
    refine ⟨UHAT.ofAffine f, fun w hw i ↦ ⟨?_, ?_⟩⟩
    · apply eVec_ext
      intro a
      have ha : a.val < d₀ := a.isLt
      simp only [UHAT.eval_ofAffine, eTake_apply, f, mkAffineMap_apply, add_zero]
      rw [Finset.sum_eq_single a]
      · simp [ha]
      · intro c _ hc; have hne : a.val ≠ c.val := fun h ↦ hc (Fin.ext h.symm); simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hnot : ¬ (5 + m + Ps.length < d₀) := lt_irrefl _
      simp [f, hnot]
  | not φ ih =>
    obtain ⟨Tφ, hTφ⟩ := ih hPs
    let Tneg := applyGadgetUHAT (d := d₀ + 1) (fun _ : Fin 1 ↦ ⟨d₀, Nat.lt_succ_self d₀⟩) notBitUHAT
    let Tdrop := UHAT.ofAffine (keepBaseAndCoord (d₀ := d₀) (k := 2) ⟨d₀ + 1, by omega⟩)
    refine ⟨Tφ.comp (Tneg.comp Tdrop), fun w hw i ↦ ?_⟩
    set hn := List.length_pos_of_ne_nil hw
    set v := uhatBaseSeq eα Ps w
    have h1 := hTφ w hw i
    have h2 := eval_applyGadgetUHAT hn (d := d₀ + 1)
      (fun _ : Fin 1 ↦ ⟨d₀, Nat.lt_succ_self d₀⟩) notBitUHAT (Tφ.eval hn v) i
    have h3 := keepBaseAndCoord_spec (d₀ := d₀) (k := 2) ⟨d₀ + 1, by omega⟩
      (Tneg.eval hn (Tφ.eval hn v) i)
    simp only [UHAT.eval_comp, Tdrop, UHAT.eval_ofAffine]
    constructor
    · rw [h3.1]
      apply eVec_ext
      intro a
      have ha1 := congrFun (congrArg (fun u : EuclideanSpace ℝ (Fin (d₀ + 1)) ↦ (u : Fin _ → ℝ))
        h2.1) (Fin.castAdd 1 a)
      have ha0 := congrFun (congrArg (fun u : EuclideanSpace ℝ (Fin d₀) ↦ (u : Fin _ → ℝ))
        h1.1) a
      rw [eTake_apply] at ha1 ha0
      exact (eTake_apply _ a).trans (ha1.trans ha0)
    · rw [h3.2, h2.2, eval_notBitUHAT hn, eVec_apply, h1.2]
      by_cases hsat : LTLMon.Sat w hw i φ <;> simp [hsat]
  | or φ ψ ih₁ ih₂ =>
    obtain ⟨Tφ, hTφ⟩ := ih₁ (fun Θ hΘ ↦ hPs Θ (List.mem_append_left _ hΘ))
    obtain ⟨Tψ, hTψ⟩ := ih₂ (fun Θ hΘ ↦ hPs Θ (List.mem_append_right _ hΘ))
    let Tboth : UHAT d₀ (d₀ + 2) := Tφ.comp (runSubUHAT (r := 1) Tψ)
    let Tor := applyGadgetUHAT (d := d₀ + 2)
      ![⟨d₀, by omega⟩, ⟨d₀ + 1, by omega⟩] orBitUHAT
    let Tdrop := UHAT.ofAffine (keepBaseAndCoord (d₀ := d₀) (k := 3) ⟨d₀ + 2, by omega⟩)
    refine ⟨Tboth.comp (Tor.comp Tdrop), fun w hw i ↦ ?_⟩
    set hn := List.length_pos_of_ne_nil hw
    set v := uhatBaseSeq eα Ps w
    have hφ1 : ∀ j, eTake (Tφ.eval hn v j) = v j := fun j ↦ (hTφ w hw j).1
    have hφ_eq : Tφ.eval hn v = fun j ↦ eAppend (v j) (eDrop (Tφ.eval hn v j)) := by
      funext j
      rw [← hφ1 j, eAppend_eTake_eDrop]
    have hsub := eval_runSubUHAT hn (r := 1) Tψ v (fun j ↦ eDrop (Tφ.eval hn v j))
      (fun j ↦ (hTψ w hw j).1) i
    have hboth : Tboth.eval hn v i =
        (runSubUHAT (r := 1) Tψ).eval hn (fun j ↦ eAppend (v j) (eDrop (Tφ.eval hn v j))) i := by
      simp only [Tboth, UHAT.eval_comp]
      conv_lhs => rw [hφ_eq]
    have hbase : ∀ a : Fin d₀, Tboth.eval hn v i ⟨a.val, by omega⟩ = v i a := by
      intro a
      rw [hboth]
      have htake := congrFun (congrArg (fun u : EuclideanSpace ℝ (Fin (d₀ + 1)) ↦ (u : Fin _ → ℝ))
        hsub.1) (Fin.castAdd 1 a)
      rw [eTake_apply, eAppend_castAdd] at htake
      exact htake
    have hbit1 : Tboth.eval hn v i ⟨d₀, by omega⟩ = if LTLMon.Sat w hw i φ then 1 else 0 := by
      rw [hboth]
      have htake := congrFun (congrArg (fun u : EuclideanSpace ℝ (Fin (d₀ + 1)) ↦ (u : Fin _ → ℝ))
        hsub.1) (Fin.natAdd d₀ (0 : Fin 1))
      rw [eTake_apply, eAppend_natAdd, eDrop_apply] at htake
      have hidx1 : (⟨d₀, by omega⟩ : Fin (d₀ + 2)) = Fin.castAdd 1 (Fin.natAdd d₀ (0 : Fin 1)) := by
        ext; simp
      have hidx2 : Fin.natAdd d₀ (0 : Fin 1) = (⟨d₀, Nat.lt_succ_self d₀⟩ : Fin (d₀ + 1)) := by
        ext; simp
      rw [hidx1, htake, hidx2]
      exact (hTφ w hw i).2
    have hbit2 : Tboth.eval hn v i ⟨d₀ + 1, by omega⟩ = if LTLMon.Sat w hw i ψ then 1 else 0 := by
      rw [hboth, hsub.2, (hTψ w hw i).2]
    have h2 := eval_applyGadgetUHAT hn (d := d₀ + 2)
      ![⟨d₀, by omega⟩, ⟨d₀ + 1, by omega⟩] orBitUHAT (Tboth.eval hn v) i
    have h3 := keepBaseAndCoord_spec (d₀ := d₀) (k := 3) ⟨d₀ + 2, by omega⟩
      (Tor.eval hn (Tboth.eval hn v) i)
    simp only [UHAT.eval_comp, Tdrop, UHAT.eval_ofAffine]
    constructor
    · rw [h3.1]
      apply eVec_ext
      intro a
      have ha1 := congrFun (congrArg (fun u : EuclideanSpace ℝ (Fin (d₀ + 2)) ↦ (u : Fin _ → ℝ))
        h2.1) ⟨a.val, by omega⟩
      rw [eTake_apply] at ha1
      exact (eTake_apply _ a).trans (ha1.trans (hbase a))
    · rw [h3.2, h2.2, eval_orBitUHAT hn, eVec_apply, eVec_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hbit1, hbit2, LTLMon.sat_or]
      by_cases hp : LTLMon.Sat w hw i φ <;> by_cases hq : LTLMon.Sat w hw i ψ <;> simp [hp, hq]
  | next φ ih =>
    obtain ⟨Tφ, hTφ⟩ := ih hPs
    let Tshift : UHAT d₀ (d₀ + 1) := Tφ.comp (.cons (nextShiftLayerUHAT d₀) .nil)
    let Tlast := applyGadgetUHAT (d := d₀ + 1)
      ![⟨d₀, Nat.lt_succ_self d₀⟩, ⟨0, by omega⟩, ⟨1, by omega⟩] lastPosUHAT
    let Tdrop := UHAT.ofAffine (keepBaseAndCoord (d₀ := d₀) (k := 2) ⟨d₀ + 1, by omega⟩)
    refine ⟨Tshift.comp (Tlast.comp Tdrop), fun w hw i ↦ ?_⟩
    set hn := List.length_pos_of_ne_nil hw
    set v := uhatBaseSeq eα Ps w
    have hTφ_coord : ∀ (j : Fin w.length) (k : Fin d₀),
        Tφ.eval hn v j (Fin.castAdd 1 k) = v j k := by
      intro j k
      have hk := congrFun (congrArg (fun u : EuclideanSpace ℝ (Fin d₀) ↦ (u : Fin _ → ℝ))
        (hTφ w hw j).1) k
      simpa [eTake_apply] using hk
    have hsh : ∀ j : Fin w.length,
        eTake (Tshift.eval hn v j) = v j ∧
        (∀ hj : j.val + 1 < w.length,
          Tshift.eval hn v j ⟨d₀, Nat.lt_succ_self d₀⟩ =
            if LTLMon.Sat w hw ⟨j.val + 1, hj⟩ φ then 1 else 0) ∧
        (Tshift.eval hn v j ⟨d₀, Nat.lt_succ_self d₀⟩ = 0 ∨
          Tshift.eval hn v j ⟨d₀, Nat.lt_succ_self d₀⟩ = 1) := by
      intro j
      have hev := eval_nextShiftLayerUHAT hd₀ hn (Tφ.eval hn v)
        (fun r ↦ (hTφ_coord r ⟨2, by omega⟩).trans (uhatBaseSeq_pos eα Ps w r).2.2.1)
        (fun r ↦ (hTφ_coord r ⟨3, by omega⟩).trans (uhatBaseSeq_pos eα Ps w r).2.2.2.1)
        (fun r ↦ (hTφ_coord r ⟨4, by omega⟩).trans (uhatBaseSeq_pos eα Ps w r).2.2.2.2) j
      simp only [Tshift, UHAT.eval_comp, UHAT.eval_cons, UHAT.eval_nil]
      refine ⟨hev.1.trans (hTφ w hw j).1, fun hj ↦ (hev.2.1 hj).trans (hTφ w hw ⟨j.val + 1, hj⟩).2,
        ?_⟩
      obtain ⟨jstar, hjs⟩ := hev.2.2
      rw [hjs, (hTφ w hw jstar).2]
      split_ifs <;> simp
    have h2 := eval_applyGadgetUHAT hn (d := d₀ + 1)
      ![⟨d₀, Nat.lt_succ_self d₀⟩, ⟨0, by omega⟩, ⟨1, by omega⟩] lastPosUHAT (Tshift.eval hn v) i
    have h3 := keepBaseAndCoord_spec (d₀ := d₀) (k := 2) ⟨d₀ + 1, by omega⟩
      (Tlast.eval hn (Tshift.eval hn v) i)
    simp only [UHAT.eval_comp, Tdrop, UHAT.eval_ofAffine]
    constructor
    · rw [h3.1]
      apply eVec_ext
      intro a
      have ha1 := congrFun (congrArg (fun u : EuclideanSpace ℝ (Fin (d₀ + 1)) ↦ (u : Fin _ → ℝ))
        h2.1) (Fin.castAdd 1 a)
      have ha0 := congrFun (congrArg (fun u : EuclideanSpace ℝ (Fin d₀) ↦ (u : Fin _ → ℝ))
        (hsh i).1) a
      rw [eTake_apply] at ha1 ha0
      exact (eTake_apply _ a).trans (ha1.trans ha0)
    · rw [h3.2, h2.2]
      have hsh_coord : ∀ (j : Fin w.length) (k : Fin d₀),
          Tshift.eval hn v j (Fin.castAdd 1 k) = v j k := by
        intro j k
        have hk := congrFun (congrArg (fun u : EuclideanSpace ℝ (Fin d₀) ↦ (u : Fin _ → ℝ))
          (hsh j).1) k
        simpa [eTake_apply] using hk
      rw [eval_lastPosUHAT hn _
        (fun j ↦ by
          simp only [eVec_apply, Matrix.cons_val_zero]
          rcases (hsh j).2.2 with h | h <;> linarith)
        (fun j ↦ by
          simp only [eVec_apply, Matrix.cons_val_zero]
          rcases (hsh j).2.2 with h | h <;> linarith)
        (fun j ↦ by
          simp only [eVec_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
          exact (hsh_coord j ⟨0, by omega⟩).trans (uhatBaseSeq_pos eα Ps w j).1)
        (fun j ↦ by
          simp only [eVec_apply, Matrix.cons_val_two]
          exact (hsh_coord j ⟨1, by omega⟩).trans (uhatBaseSeq_pos eα Ps w j).2.1) i]
      simp only [eVec_apply, Matrix.cons_val_zero, LTLMon.sat_next]
      split_ifs with hi hsat hsat'
      · obtain ⟨_, hs⟩ := hsat
        rw [(hsh i).2.1 hi]; simp [hs]
      · rw [(hsh i).2.1 hi]
        have hns : ¬ LTLMon.Sat w hw ⟨i.val + 1, hi⟩ φ := fun h ↦ hsat ⟨hi, h⟩
        simp [hns]
      · exfalso; obtain ⟨hi', _⟩ := hsat'; exact hi hi'
      · rfl
  | untilOp φ ψ ih₁ ih₂ =>
    obtain ⟨Tφ, hTφ⟩ := ih₁ (fun Θ hΘ ↦ hPs Θ (List.mem_append_left _ hΘ))
    obtain ⟨Tψ, hTψ⟩ := ih₂ (fun Θ hΘ ↦ hPs Θ (List.mem_append_right _ hΘ))
    let Tboth : UHAT d₀ (d₀ + 2) := Tφ.comp (runSubUHAT (r := 1) Tψ)
    let diffAff : EuclideanSpace ℝ (Fin (d₀ + 2)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d₀ + 3)) :=
      mkAffineMap (fun r c ↦
        if r.val < d₀ + 2 ∧ r.val = c.val then 1
        else if r.val = d₀ + 2 ∧ c.val = d₀ then 1
        else if r.val = d₀ + 2 ∧ c.val = d₀ + 1 then -1
        else 0) (fun _ ↦ 0)
    let Tchi : UHAT d₀ (d₀ + 3) :=
      Tboth.comp (.cons (.affine diffAff) (.cons (.relu ⟨d₀ + 2, by omega⟩) .nil))
    let Tchi' : UHAT d₀ (d₀ + 4) :=
      Tchi.comp (applyGadgetUHAT (d := d₀ + 3)
        ![⟨d₀ + 2, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩] lastPosUHAT)
    let Tfin : UHAT d₀ (d₀ + 1) := Tchi'.comp (.cons (untilAttnLayerUHAT d₀) .nil)
    refine ⟨Tfin, fun w hw i ↦ ?_⟩
    set hn := List.length_pos_of_ne_nil hw
    set v := uhatBaseSeq eα Ps w
    have hφ1 : ∀ j, eTake (Tφ.eval hn v j) = v j := fun j ↦ (hTφ w hw j).1
    have hφ_eq : Tφ.eval hn v = fun j ↦ eAppend (v j) (eDrop (Tφ.eval hn v j)) := by
      funext j
      rw [← hφ1 j, eAppend_eTake_eDrop]
    have hboth_spec : ∀ j : Fin w.length,
        (∀ a : Fin d₀, Tboth.eval hn v j ⟨a.val, by omega⟩ = v j a) ∧
        Tboth.eval hn v j ⟨d₀, by omega⟩ = (if LTLMon.Sat w hw j φ then 1 else 0) ∧
        Tboth.eval hn v j ⟨d₀ + 1, by omega⟩ = (if LTLMon.Sat w hw j ψ then 1 else 0) := by
      intro j
      have hsub := eval_runSubUHAT hn (r := 1) Tψ v (fun r ↦ eDrop (Tφ.eval hn v r))
        (fun r ↦ (hTψ w hw r).1) j
      have hb : Tboth.eval hn v j =
          (runSubUHAT (r := 1) Tψ).eval hn (fun r ↦ eAppend (v r) (eDrop (Tφ.eval hn v r))) j := by
        simp only [Tboth, UHAT.eval_comp]
        conv_lhs => rw [hφ_eq]
      refine ⟨fun a ↦ ?_, ?_, ?_⟩
      · rw [hb]
        have ht := congrFun (congrArg (fun u : EuclideanSpace ℝ (Fin (d₀ + 1)) ↦ (u : Fin _ → ℝ))
          hsub.1) (Fin.castAdd 1 a)
        rw [eTake_apply, eAppend_castAdd] at ht
        exact ht
      · rw [hb]
        have ht := congrFun (congrArg (fun u : EuclideanSpace ℝ (Fin (d₀ + 1)) ↦ (u : Fin _ → ℝ))
          hsub.1) (Fin.natAdd d₀ (0 : Fin 1))
        rw [eTake_apply, eAppend_natAdd, eDrop_apply] at ht
        have hidx1 : (⟨d₀, by omega⟩ : Fin (d₀ + 2)) =
            Fin.castAdd 1 (Fin.natAdd d₀ (0 : Fin 1)) := by
          ext; simp
        have hidx2 : Fin.natAdd d₀ (0 : Fin 1) = (⟨d₀, Nat.lt_succ_self d₀⟩ : Fin (d₀ + 1)) := by
          ext; simp
        rw [hidx1, ht, hidx2]
        exact (hTφ w hw j).2
      · rw [hb, hsub.2, (hTψ w hw j).2]
    have hchi_spec : ∀ j : Fin w.length,
        (∀ a : Fin (d₀ + 2), Tchi.eval hn v j ⟨a.val, by omega⟩ = Tboth.eval hn v j a) ∧
        Tchi.eval hn v j ⟨d₀ + 2, by omega⟩ =
          if LTLMon.Sat w hw j φ ∧ ¬ LTLMon.Sat w hw j ψ then 1 else 0 := by
      intro j
      simp only [Tchi, UHAT.eval_comp, UHAT.eval_cons, UHAT.eval_nil, UHATLayer.eval_relu,
        UHATLayer.eval_affine]
      constructor
      · intro a
        have hne : (⟨a.val, by omega⟩ : Fin (d₀ + 3)) ≠ ⟨d₀ + 2, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [reluCoord_apply]
        simp only [hne, ↓reduceIte]
        dsimp only [diffAff]
        rw [mkAffineMap_apply, add_zero, Finset.sum_eq_single a]
        · simp [a.isLt]
        · intro c _ hc
          have hne' : a.val ≠ c.val := fun h ↦ hc (Fin.ext h.symm)
          have hlt : a.val < d₀ + 2 := a.isLt
          have hne2 : a.val ≠ d₀ + 2 := by omega
          simp [hne', hne2]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [reluCoord_apply]
        simp only [↓reduceIte]
        dsimp only [diffAff]
        rw [mkAffineMap_apply, add_zero]
        have hsum : ∑ c : Fin (d₀ + 2),
            (if d₀ + 2 < d₀ + 2 ∧ d₀ + 2 = c.val then (1 : ℝ)
              else if d₀ + 2 = d₀ + 2 ∧ c.val = d₀ then 1
              else if d₀ + 2 = d₀ + 2 ∧ c.val = d₀ + 1 then -1
              else 0) * Tboth.eval hn v j c =
            Tboth.eval hn v j ⟨d₀, by omega⟩ - Tboth.eval hn v j ⟨d₀ + 1, by omega⟩ := by
          have hsub : ∑ c : Fin (d₀ + 2),
              (if d₀ + 2 < d₀ + 2 ∧ d₀ + 2 = c.val then (1 : ℝ)
                else if d₀ + 2 = d₀ + 2 ∧ c.val = d₀ then 1
                else if d₀ + 2 = d₀ + 2 ∧ c.val = d₀ + 1 then -1
                else 0) * Tboth.eval hn v j c =
              ∑ c ∈ ({⟨d₀, by omega⟩, ⟨d₀ + 1, by omega⟩} : Finset (Fin (d₀ + 2))),
                (if d₀ + 2 < d₀ + 2 ∧ d₀ + 2 = c.val then (1 : ℝ)
                  else if d₀ + 2 = d₀ + 2 ∧ c.val = d₀ then 1
                  else if d₀ + 2 = d₀ + 2 ∧ c.val = d₀ + 1 then -1
                  else 0) * Tboth.eval hn v j c := by
            refine (Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ ?_).symm
            have hc0 : c.val ≠ d₀ := fun h ↦
              hc (by simp only [Finset.mem_insert, Finset.mem_singleton]; left; exact Fin.ext h)
            have hc1 : c.val ≠ d₀ + 1 := fun h ↦
              hc (by simp only [Finset.mem_insert, Finset.mem_singleton]; right; exact Fin.ext h)
            simp [hc0, hc1]
          rw [hsub, Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_singleton]
          simp only [lt_irrefl, false_and, ↓reduceIte, true_and, Nat.add_eq_left, one_ne_zero,
            one_mul, neg_mul, sub_eq_add_neg]
        rw [hsum, (hboth_spec j).2.1, (hboth_spec j).2.2]
        by_cases hp : LTLMon.Sat w hw j φ <;> by_cases hq : LTLMon.Sat w hw j ψ <;>
          simp [hp, hq]
    have hchi'_spec : ∀ j : Fin w.length,
        (∀ a : Fin d₀, Tchi'.eval hn v j ⟨a.val, by omega⟩ = v j a) ∧
        Tchi'.eval hn v j ⟨d₀ + 1, by omega⟩ = (if LTLMon.Sat w hw j ψ then 1 else 0) ∧
        Tchi'.eval hn v j ⟨d₀ + 3, by omega⟩ =
          if j.val + 1 < w.length ∧ LTLMon.Sat w hw j φ ∧ ¬ LTLMon.Sat w hw j ψ then 1 else 0 := by
      intro j
      have h2 := eval_applyGadgetUHAT hn (d := d₀ + 3)
        ![⟨d₀ + 2, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩] lastPosUHAT (Tchi.eval hn v) j
      simp only [Tchi', UHAT.eval_comp]
      have hkeep : ∀ a : Fin (d₀ + 3),
          (applyGadgetUHAT (d := d₀ + 3)
            ![⟨d₀ + 2, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩] lastPosUHAT).eval hn
              (Tchi.eval hn v) j (Fin.castAdd 1 a) = Tchi.eval hn v j a := by
        intro a
        have ha := congrFun (congrArg (fun u : EuclideanSpace ℝ (Fin (d₀ + 3)) ↦ (u : Fin _ → ℝ))
          h2.1) a
        simpa [eTake_apply] using ha
      refine ⟨fun a ↦ ?_, ?_, ?_⟩
      · have h1 := hkeep ⟨a.val, by omega⟩
        exact h1.trans (((hchi_spec j).1 ⟨a.val, by omega⟩).trans ((hboth_spec j).1 a))
      · have h1 := hkeep ⟨d₀ + 1, by omega⟩
        exact h1.trans (((hchi_spec j).1 ⟨d₀ + 1, by omega⟩).trans (hboth_spec j).2.2)
      · rw [h2.2, eval_lastPosUHAT hn _
          (fun r ↦ by
            simp only [eVec_apply, Matrix.cons_val_zero, (hchi_spec r).2]
            split_ifs <;> linarith)
          (fun r ↦ by
            simp only [eVec_apply, Matrix.cons_val_zero, (hchi_spec r).2]
            split_ifs <;> linarith)
          (fun r ↦ by
            simp only [eVec_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
            exact (((hchi_spec r).1 ⟨0, by omega⟩).trans ((hboth_spec r).1 ⟨0, by omega⟩)).trans
              (uhatBaseSeq_pos eα Ps w r).1)
          (fun r ↦ by
            simp only [eVec_apply, Matrix.cons_val_two]
            exact (((hchi_spec r).1 ⟨1, by omega⟩).trans ((hboth_spec r).1 ⟨1, by omega⟩)).trans
              (uhatBaseSeq_pos eα Ps w r).2.1) j]
        simp only [eVec_apply, Matrix.cons_val_zero, (hchi_spec j).2]
        by_cases hlt : j.val + 1 < w.length <;>
          by_cases hp : LTLMon.Sat w hw j φ <;> by_cases hq : LTLMon.Sat w hw j ψ <;>
          simp [hlt, hp, hq]
    have hb_bin : ∀ j : Fin w.length,
        Tchi'.eval hn v j ⟨d₀ + 3, by omega⟩ = 0 ∨ Tchi'.eval hn v j ⟨d₀ + 3, by omega⟩ = 1 := by
      intro j; rw [(hchi'_spec j).2.2]; split_ifs <;> simp
    have hb_last : Tchi'.eval hn v ⟨w.length - 1, Nat.sub_lt hn Nat.one_pos⟩ ⟨d₀ + 3, by omega⟩ =
        0 := by
      rw [(hchi'_spec _).2.2]
      have hnot : ¬ (w.length - 1 + 1 < w.length) := by omega
      simp [hnot]
    obtain ⟨j₀, hij₀, hb0, hmin⟩ := exists_min_zero_ge hn
      (fun j ↦ Tchi'.eval hn v j ⟨d₀ + 3, by omega⟩) hb_bin hb_last i
    have hfin := eval_untilAttnLayerUHAT hd₀ hn (Tchi'.eval hn v)
      (fun r ↦ ((hchi'_spec r).1 ⟨3, by omega⟩).trans (uhatBaseSeq_pos eα Ps w r).2.2.2.1)
      (fun r ↦ ((hchi'_spec r).1 ⟨4, by omega⟩).trans (uhatBaseSeq_pos eα Ps w r).2.2.2.2)
      hb_bin i j₀ hij₀ hb0 hmin
    simp only [Tfin, UHAT.eval_comp, UHAT.eval_cons, UHAT.eval_nil]
    constructor
    · rw [hfin.1]
      apply eVec_ext
      intro a
      exact (eTake_apply _ a).trans ((hchi'_spec i).1 a)
    · rw [hfin.2, (hchi'_spec j₀).2.1]
      have h0_prop : ¬ (j₀.val + 1 < w.length ∧ LTLMon.Sat w hw j₀ φ ∧ ¬ LTLMon.Sat w hw j₀ ψ) := by
        intro hc
        have h1 : Tchi'.eval hn v j₀ ⟨d₀ + 3, by omega⟩ = 1 := by
          rw [(hchi'_spec j₀).2.2]; simp [hc]
        linarith
      have hmin_prop : ∀ k : Fin w.length, i ≤ k → k < j₀ →
          k.val + 1 < w.length ∧ LTLMon.Sat w hw k φ ∧ ¬ LTLMon.Sat w hw k ψ := by
        intro k hik hkj
        have h1 := hmin k hik hkj
        rw [(hchi'_spec k).2.2] at h1
        by_contra hnc
        simp only [hnc, ↓reduceIte] at h1
        linarith
      have hiff := until_iff_at_first_zero (fun k ↦ LTLMon.Sat w hw k φ)
        (fun k ↦ LTLMon.Sat w hw k ψ) i j₀ hij₀ h0_prop hmin_prop
      rw [LTLMon.sat_untilOp]
      by_cases hq : LTLMon.Sat w hw j₀ ψ
      · simp [hiff.mpr hq, hq]
      · simp [mt hiff.mp hq, hq]

/-- **Proposition 3 (`\label{main:ltl}`, `main.tex:352-355`)**: Every `LTL(Mon)`-definable language
over a finite alphabet `α` is accepted by a Unique Hard Attention Transformer (`UHAT`). -/
theorem ltlMon_uhat_accepted {α : Type*} [Finite α] (φ : LTLMon α) :
    IsUHATLanguage φ.lang := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let m := Fintype.card α
  let eα : α ≃ Fin m := Fintype.equivFin α
  let Ps := ltlPreds φ
  obtain ⟨T, hT⟩ := ltlMon_uhat_poswise eα Ps φ (fun _ h ↦ h)
  simp only [uhatPropBit_eq] at hT
  let d₀ := 5 + m + Ps.length
  let readoutAff : EuclideanSpace ℝ (Fin (d₀ + 1)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    mkAffineMap (fun _ c ↦ if c.val = d₀ then 2 else 0) (fun _ ↦ -1)
  rw [isUHATLanguage_iff]
  refine ⟨d₀, 1, T.comp (UHAT.ofAffine readoutAff), ?_⟩
  rw [UHAT.accepts_iff]
  refine ⟨uhatTokenEmb eα Ps.length, uhatPosEnc m Ps, stdBasis 0, fun w hw ↦ ?_⟩
  have hval : (T.comp (UHAT.ofAffine readoutAff)).evalWord
      (uhatTokenEmb eα Ps.length) (uhatPosEnc m Ps) (stdBasis 0) w hw =
      2 * (if LTLMon.Sat w hw ⟨0, List.length_pos_of_ne_nil hw⟩ φ then (1 : ℝ) else 0) - 1 := by
    rw [UHAT.evalWord_eq, inner_stdBasis_left, UHAT.eval_comp, UHAT.eval_ofAffine]
    dsimp only [readoutAff]
    rw [mkAffineMap_apply]
    have hsum : ∑ c : Fin (d₀ + 1), (if c.val = d₀ then (2 : ℝ) else 0) *
        T.eval (List.length_pos_of_ne_nil hw) (uhatBaseSeq eα Ps w)
          ⟨0, List.length_pos_of_ne_nil hw⟩ c =
        2 * T.eval (List.length_pos_of_ne_nil hw) (uhatBaseSeq eα Ps w)
          ⟨0, List.length_pos_of_ne_nil hw⟩ ⟨d₀, Nat.lt_succ_self d₀⟩ := by
      rw [Finset.sum_eq_single ⟨d₀, Nat.lt_succ_self d₀⟩]
      · simp
      · intro c _ hc; have hne : c.val ≠ d₀ := fun h ↦ hc (Fin.ext h); simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    change (∑ c : Fin (d₀ + 1), (if c.val = d₀ then (2 : ℝ) else 0) *
        T.eval (List.length_pos_of_ne_nil hw) (uhatBaseSeq eα Ps w)
          ⟨0, List.length_pos_of_ne_nil hw⟩ c) + (-1) = _
    rw [hsum, (hT w hw ⟨0, List.length_pos_of_ne_nil hw⟩).2]
    ring
  rw [hval, mem_ltlMonLang_iff]
  constructor
  · rintro ⟨_, hsat⟩; simp [hsat]
  · intro hnot
    have hns : ¬ LTLMon.Sat w hw ⟨0, List.length_pos_of_ne_nil hw⟩ φ := fun h ↦ hnot ⟨hw, h⟩
    simp [hns]

/-- **Theorem 1 (`\label{main:fo}`, `main.tex:317-320`)**: Every `FO(Mon)`-definable language over
a finite alphabet `α` is accepted by a Unique Hard Attention Transformer (`UHAT`). -/
theorem foMon_uhat_accepted {α : Type*} [Finite α] (φ : (foMonLanguage α).Sentence) :
    IsUHATLanguage (foMonLang φ) := by
  obtain ⟨ψ, hψ⟩ := foMon_to_ltlMon φ
  rw [hψ]
  exact ltlMon_uhat_accepted ψ

end Papers.arxiv_2310_03817
