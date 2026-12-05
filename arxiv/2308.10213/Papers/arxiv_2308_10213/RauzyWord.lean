module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Woojin Choi, Hyosang Kang, Jeonghoon Rhee,
   Youchan Oh, "The boundary of Rauzy fractal and discrete tilings", arXiv:2308.10213 (v1),
   https://arxiv.org/abs/2308.10213v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10213.Basic

import Mathlib.Data.Int.GCD

/-!
# Tribonacci Word Lengths, Rauzy Eigenvector Injectivity, and Rauzy Points

Properties of tribonacci word lengths and prefixes, the explicit Perron–Frobenius eigenvector
`[λ^2, λ, 1]` for the Rauzy substitution `sigma0`, irrationality-based injectivity of `planeCoords`
on integral vectors, and unique length identification of 2D Rauzy points in `R_n` and `R`.

## Main declarations

* `Papers.arxiv_2308_10213.tribonacciLen`, `Papers.arxiv_2308_10213.tribonacciInf`,
  `Papers.arxiv_2308_10213.tribonacciWord_isPrefix_succ`,
  `Papers.arxiv_2308_10213.tribonacciWord_isPrefix_of_le`,
  `Papers.arxiv_2308_10213.isPrefix_tribonacciWord_iff`,
  `Papers.arxiv_2308_10213.tribonacciWord_prefix_pair`,
  `Papers.arxiv_2308_10213.tribonacciWord_append_prefix_isPrefix`:
  lengths, infinite fixed point `tribonacciInf`, prefix characterizations, and concatenation lemmas
  for tribonacci words.
* `Papers.arxiv_2308_10213.rauzyEigenvector`,
  `Papers.arxiv_2308_10213.tendsto_normalized_wordVecReal_tribonacci`,
  `Papers.arxiv_2308_10213.rauzyCoords`,
  `Papers.arxiv_2308_10213.not_mem_span_rauzyEigenvector_of_intVec`,
  `Papers.arxiv_2308_10213.rauzyCoords_intVec_injective`:
  the explicit Rauzy Perron eigenvector `[λ^2, λ, 1]`, convergence of normalized tribonacci word
  vectors to its unit normalization, the 2D projection `rauzyCoords`, and injectivity of
  `rauzyCoords` on `ℤ^3`.
* `Papers.arxiv_2308_10213.rauzyPoint`, `Papers.arxiv_2308_10213.rauzyDomainAt2D`,
  `Papers.arxiv_2308_10213.rauzySet`, `Papers.arxiv_2308_10213.rauzyPoint_injective`,
  `Papers.arxiv_2308_10213.rauzyLength`, `Papers.arxiv_2308_10213.rauzyLength_add`,
  `Papers.arxiv_2308_10213.rauzyPoint_add_tribonacciLen_of_lt`:
  2D Rauzy points, finite and full Rauzy domains `R_n` and `R`, injectivity of `rauzyPoint`,
  the unique word length `rauzyLength` of a Rauzy point, and length-addition identities.

## Source correspondence

* `\label{sec:rauzy-fractal}`, `\label{eqn:an-recursive}`: `tribonacciLen`,
  `tribonacciLen_succ_succ_succ`, `tribonacciWord_isPrefix_of_le`, `tribonacciInf`,
  `infPrefix_tribonacciInf_tribonacciLen`, `isPrefix_tribonacciWord_iff`,
  `tendsto_normalized_wordVecReal_tribonacci`.
* `\label{sec:rauzy-const-1}`, `\label{eqn:rn}`: `rauzyEigenvector`, `rauzyCoords`,
  `rauzyPoint`, `rauzyDomainAt2D`, `rauzySet`, `mem_rauzyDomainAt2D_iff`, `rauzyDomainAt2D_mono`,
  `mem_rauzySet_iff`, `rauzyPoint_injective`, `rauzyLength`.
* `\label{lem:xbn}`, `\label{eqn:lwl}`: `tribonacciWord_prefix_pair`,
  `tribonacciWord_append_prefix_isPrefix`, `rauzyPoint_add_tribonacciLen`,
  `rauzyPoint_add_tribonacciLen_of_lt`, `add_rauzyPoint_tribonacciLen_mem_rauzyDomainAt2D`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix
open scoped Topology

namespace Papers.arxiv_2308_10213

/-! ### 1. Tribonacci word lengths, prefixes, and infinite word -/

section TribonacciWords

/-- The length of the `n`-th tribonacci word `tribonacciWord n`. -/
def tribonacciLen (n : ℕ) : ℕ :=
  (tribonacciWord n).length

/-- Definitional expansion of `tribonacciLen`. -/
theorem tribonacciLen_def (n : ℕ) : tribonacciLen n = (tribonacciWord n).length := rfl

/-- Explicit value `tribonacciLen 0 = 1`. -/
theorem tribonacciLen_zero : tribonacciLen 0 = 1 := by decide

/-- Explicit value `tribonacciLen 1 = 2`. -/
theorem tribonacciLen_one : tribonacciLen 1 = 2 := by decide

/-- Explicit value `tribonacciLen 2 = 4`. -/
theorem tribonacciLen_two : tribonacciLen 2 = 4 := by decide

/-- Explicit value `tribonacciLen 3 = 7`. -/
theorem tribonacciLen_three : tribonacciLen 3 = 7 := by decide

/-- Explicit value `tribonacciLen 4 = 13`. -/
theorem tribonacciLen_four : tribonacciLen 4 = 13 := by decide

/-- Tribonacci length recurrence `tribonacciLen (n + 3) = ...`. -/
theorem tribonacciLen_succ_succ_succ (n : ℕ) :
    tribonacciLen (n + 3) =
      tribonacciLen (n + 2) + tribonacciLen (n + 1) + tribonacciLen n := by
  simp only [tribonacciLen_def, tribonacciWord_succ_succ_succ, List.length_append]

/-- Every tribonacci word has strictly positive length. -/
theorem tribonacciLen_pos (n : ℕ) : 0 < tribonacciLen n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | k + 3 =>
      rw [tribonacciLen_succ_succ_succ]
      have hk := ih k (by omega)
      omega

/-- Successive tribonacci word lengths are strictly increasing. -/
theorem tribonacciLen_lt_succ (n : ℕ) : tribonacciLen n < tribonacciLen (n + 1) := by
  match n with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | k + 3 =>
    have hrec := tribonacciLen_succ_succ_succ (k + 1)
    have h2 := tribonacciLen_pos (k + 1)
    rw [show k + 3 + 1 = k + 1 + 3 by omega, hrec, show k + 1 + 2 = k + 3 by omega]
    omega

/-- `tribonacciLen` is strictly monotone on `ℕ`. -/
theorem tribonacciLen_strictMono : StrictMono tribonacciLen :=
  strictMono_nat_of_lt_succ tribonacciLen_lt_succ

/-- `tribonacciLen` is monotone on `ℕ`. -/
theorem tribonacciLen_mono : Monotone tribonacciLen :=
  tribonacciLen_strictMono.monotone

/-- Lower bound `n + 1 ≤ tribonacciLen n`. -/
theorem add_one_le_tribonacciLen (n : ℕ) : n + 1 ≤ tribonacciLen n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (tribonacciLen_lt_succ n))

/-- Lower bound `n ≤ tribonacciLen n`. -/
theorem le_tribonacciLen (n : ℕ) : n ≤ tribonacciLen n :=
  tribonacciLen_strictMono.id_le n

/-- For `2 ≤ n`, `tribonacciLen (n + 1) = tribonacciLen n + tribonacciLen (n - 1) +
tribonacciLen (n - 2)`. -/
theorem tribonacciLen_succ_eq_add_pair {n : ℕ} (hn : 2 ≤ n) :
    tribonacciLen (n + 1) =
      tribonacciLen n + tribonacciLen (n - 1) + tribonacciLen (n - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 2 + k = k + 2 by omega, show k + 2 + 1 = k + 3 by omega,
    show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
  exact tribonacciLen_succ_succ_succ k

/-- Each tribonacci word is a prefix of the next one. -/
theorem tribonacciWord_isPrefix_succ (n : ℕ) :
    tribonacciWord n <+: tribonacciWord (n + 1) :=
  isProlongable_sigma0.iterWord_isPrefix_succ n

/-- Prefix monotonicity of `tribonacciWord` under `m ≤ n`. -/
theorem tribonacciWord_isPrefix_of_le {m n : ℕ} (h : m ≤ n) :
    tribonacciWord m <+: tribonacciWord n :=
  isProlongable_sigma0.iterWord_isPrefix_of_le h

/-- The infinite tribonacci word, defined as the fixed point of `sigma0` starting at `0`. -/
noncomputable def tribonacciInf : ℕ → Fin 3 :=
  sigma0.fixedPoint isProlongable_sigma0

/-- Definitional expansion of `tribonacciInf`. -/
theorem tribonacciInf_def : tribonacciInf = sigma0.fixedPoint isProlongable_sigma0 := rfl

@[simp, grind =]
theorem tribonacciInf_zero : tribonacciInf 0 = 0 :=
  WordMorphism.fixedPoint_zero isProlongable_sigma0

/-- Every in-bounds character of `tribonacciWord n` agrees with `tribonacciInf`. -/
theorem getElem_tribonacciWord_eq_tribonacciInf (n : ℕ) {i : ℕ} (hi : i < tribonacciLen n) :
    (tribonacciWord n)[i] = tribonacciInf i :=
  WordMorphism.getElem_iterWord_eq_fixedPoint isProlongable_sigma0 n hi

/-- The prefix of `tribonacciInf` of length `tribonacciLen n` is `tribonacciWord n`. -/
theorem infPrefix_tribonacciInf_tribonacciLen (n : ℕ) :
    List.infPrefix tribonacciInf (tribonacciLen n) = tribonacciWord n :=
  WordMorphism.infPrefix_fixedPoint_iterWord isProlongable_sigma0 n

/-- A finite word `p` is a prefix of `tribonacciWord n` iff `p.length ≤ tribonacciLen n` and `p`
is the corresponding finite prefix of `tribonacciInf`. -/
theorem isPrefix_tribonacciWord_iff {n : ℕ} {p : List (Fin 3)} :
    p <+: tribonacciWord n ↔
      p.length ≤ tribonacciLen n ∧ p = List.infPrefix tribonacciInf p.length := by
  constructor
  · intro hp
    have hlen : p.length ≤ tribonacciLen n := hp.length_le
    refine ⟨hlen, ?_⟩
    rcases hp with ⟨t, ht⟩
    have htake : (tribonacciWord n).take p.length = p := by
      rw [← ht]
      exact List.take_left
    rw [← infPrefix_tribonacciInf_tribonacciLen n, List.infPrefix_take,
      Nat.min_eq_left hlen] at htake
    exact htake.symm
  · rintro ⟨hlen, hp⟩
    rw [hp, ← infPrefix_tribonacciInf_tribonacciLen n]
    exact List.infPrefix_prefix_of_le hlen

/-- The prefix `List.infPrefix tribonacciInf l` is a prefix of `tribonacciWord n` iff
`l ≤ tribonacciLen n`. -/
theorem infPrefix_tribonacciInf_isPrefix_tribonacciWord_iff {l n : ℕ} :
    List.infPrefix tribonacciInf l <+: tribonacciWord n ↔ l ≤ tribonacciLen n := by
  rw [isPrefix_tribonacciWord_iff, List.length_infPrefix]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, rfl⟩⟩

/-- For `2 ≤ n`, `tribonacciWord (n - 1) ++ tribonacciWord (n - 2)` is a prefix of
`tribonacciWord n`. -/
theorem tribonacciWord_prefix_pair {n : ℕ} (hn : 2 ≤ n) :
    tribonacciWord (n - 1) ++ tribonacciWord (n - 2) <+: tribonacciWord n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  cases k with
  | zero => decide
  | succ m =>
    have h := List.prefix_append (tribonacciWord (m + 2) ++ tribonacciWord (m + 1))
      (tribonacciWord m)
    rw [← tribonacciWord_succ_succ_succ] at h
    rw [show 2 + (m + 1) = m + 3 by omega, show m + 3 - 1 = m + 2 by omega,
      show m + 3 - 2 = m + 1 by omega]
    exact h

/-- For `2 ≤ n`, appending a short prefix `p` of `tribonacciWord (n + 1)` (of length at most
`tribonacciLen (n - 1) + tribonacciLen (n - 2)`) to `tribonacciWord n` stays a prefix of
`tribonacciWord (n + 1)`. -/
theorem tribonacciWord_append_prefix_isPrefix {n : ℕ} (hn : 2 ≤ n) {p : List (Fin 3)}
    (hp : p <+: tribonacciWord (n + 1))
    (hlen : p.length ≤ tribonacciLen (n - 1) + tribonacciLen (n - 2)) :
    tribonacciWord n ++ p <+: tribonacciWord (n + 1) := by
  have hp_inf : p = List.infPrefix tribonacciInf p.length :=
    (isPrefix_tribonacciWord_iff.mp hp).2
  let q : List (Fin 3) := tribonacciWord (n - 1) ++ tribonacciWord (n - 2)
  have hq_pref : q <+: tribonacciWord (n + 1) :=
    (tribonacciWord_prefix_pair hn).trans (tribonacciWord_isPrefix_succ n)
  have hq_inf : q = List.infPrefix tribonacciInf q.length :=
    (isPrefix_tribonacciWord_iff.mp hq_pref).2
  have hpq : p <+: q := by
    rw [hp_inf, hq_inf]
    exact List.infPrefix_prefix_of_le (by simpa [q, tribonacciLen_def] using hlen)
  have hsplit : tribonacciWord (n + 1) = tribonacciWord n ++ q := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    dsimp only [q]
    rw [show 2 + k = k + 2 by omega, show k + 2 + 1 = k + 3 by omega,
      show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega,
      tribonacciWord_succ_succ_succ k, List.append_assoc]
  rw [hsplit]
  rcases hpq with ⟨t, ht⟩
  exact ⟨t, by simp [q, ← ht, List.append_assoc]⟩

end TribonacciWords

/-! ### 2. Rauzy eigenvector and injectivity of `planeCoords` on integer vectors -/

section RauzyEigenvectorAndInjectivity

/-- The explicit Perron–Frobenius eigenvector `[λ^2, λ, 1]` of `substMatrix sigma0`. -/
noncomputable def rauzyEigenvector : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![rauzyPisot ^ 2, rauzyPisot, 1]

/-- Definitional expansion of `rauzyEigenvector`. -/
theorem rauzyEigenvector_def :
    rauzyEigenvector = WithLp.toLp 2 ![rauzyPisot ^ 2, rauzyPisot, 1] := rfl

@[simp, grind =]
theorem rauzyEigenvector_zero : rauzyEigenvector 0 = rauzyPisot ^ 2 := rfl

@[simp, grind =]
theorem rauzyEigenvector_one : rauzyEigenvector 1 = rauzyPisot := rfl

@[simp, grind =]
theorem rauzyEigenvector_two : rauzyEigenvector 2 = 1 := rfl

/-- The `2`-nd coordinate of `rauzyEigenvector` is nonzero. -/
theorem rauzyEigenvector_two_ne_zero : rauzyEigenvector 2 ≠ 0 := by
  rw [rauzyEigenvector_two]
  exact one_ne_zero

/-- All coordinates of `rauzyEigenvector` are strictly positive. -/
theorem rauzyEigenvector_pos (i : Fin 3) : 0 < rauzyEigenvector i := by
  have h1 : 0 < rauzyPisot := zero_lt_one.trans one_lt_rauzyPisot
  fin_cases i <;> simp [h1]

/-- `rauzyEigenvector` is a `rauzyPisot`-eigenvector of `(substMatrix sigma0).map Int.cast`. -/
theorem substMatrix_sigma0_mulVec_rauzyEigenvector :
    ((substMatrix sigma0).map (Int.cast : ℤ → ℝ)) *ᵥ (rauzyEigenvector : Fin 3 → ℝ) =
      rauzyPisot • (rauzyEigenvector : Fin 3 → ℝ) := by
  ext i
  rw [substMatrix_sigma0]
  fin_cases i
  · simp [mulVec, dotProduct, Fin.sum_univ_three, rauzyEigenvector_def]
    linarith [rauzyPisot_cube_eq]
  · simp [mulVec, dotProduct, Fin.sum_univ_three, rauzyEigenvector_def]
    ring
  · simp [mulVec, dotProduct, Fin.sum_univ_three, rauzyEigenvector_def]

/-- The normalized real word vectors of `tribonacciWord n` converge to the unit positive Perron
eigenvector `(‖rauzyEigenvector‖)⁻¹ • rauzyEigenvector`. -/
theorem tendsto_normalized_wordVecReal_tribonacci :
    Tendsto
      (fun n ↦ (‖wordVecReal (tribonacciWord n)‖)⁻¹ • wordVecReal (tribonacciWord n))
      atTop (𝓝 ((‖rauzyEigenvector‖)⁻¹ • rauzyEigenvector)) := by
  obtain ⟨vInf, hvInf_norm, hvInf_pos, hvInf_eig, hvInf_tendsto⟩ :=
    tendsto_normalized_wordVecReal_of_isPrimitive sigma0 isPrimitive_substMatrix_sigma0_real
  rw [perronRoot_substMatrix_sigma0] at hvInf_eig
  have hrow1 : vInf 0 = rauzyPisot * vInf 1 := by
    have h := congr_fun hvInf_eig 1
    rw [substMatrix_sigma0] at h
    simpa [mulVec, dotProduct, Fin.sum_univ_three] using h
  have hrow2 : vInf 1 = rauzyPisot * vInf 2 := by
    have h := congr_fun hvInf_eig 2
    rw [substMatrix_sigma0] at h
    simpa [mulVec, dotProduct, Fin.sum_univ_three] using h
  have hvInf_eq : vInf = (vInf 2) • rauzyEigenvector := by
    ext i
    fin_cases i
    · change vInf 0 = vInf 2 * rauzyEigenvector 0
      rw [hrow1, hrow2, rauzyEigenvector_zero]
      ring
    · change vInf 1 = vInf 2 * rauzyEigenvector 1
      rw [hrow2, rauzyEigenvector_one]
      ring
    · change vInf 2 = vInf 2 * rauzyEigenvector 2
      rw [rauzyEigenvector_two, mul_one]
  have hv2_pos : 0 < vInf 2 := hvInf_pos 2
  have hnorm_eq : ‖vInf‖ = vInf 2 * ‖rauzyEigenvector‖ := by
    calc
      ‖vInf‖ = ‖(vInf 2) • rauzyEigenvector‖ := congrArg norm hvInf_eq
      _ = vInf 2 * ‖rauzyEigenvector‖ := by rw [norm_smul, Real.norm_of_nonneg hv2_pos.le]
  have hv2_eq : vInf 2 = (‖rauzyEigenvector‖)⁻¹ :=
    eq_inv_of_mul_eq_one_left (hnorm_eq.symm.trans hvInf_norm)
  have hvInf_target : vInf = (‖rauzyEigenvector‖)⁻¹ • rauzyEigenvector := by
    rw [hvInf_eq, hv2_eq]
  rw [hvInf_target] at hvInf_tendsto
  simpa only [tribonacciWord_def] using hvInf_tendsto

/-- The 2D coordinate projection into the contracting plane of `rauzyEigenvector`. -/
noncomputable def rauzyCoords :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  planeCoords rauzyEigenvector rauzyEigenvector_two_ne_zero

/-- Definitional expansion of `rauzyCoords`. -/
theorem rauzyCoords_def :
    rauzyCoords = planeCoords rauzyEigenvector rauzyEigenvector_two_ne_zero := rfl

/-- `rauzyCoords` is invariant under orthogonal projection onto `contractingPlane rauzyEigenvector`.
-/
@[simp]
theorem rauzyCoords_contractingProj (p : EuclideanSpace ℝ (Fin 3)) :
    rauzyCoords (contractingProj rauzyEigenvector p) = rauzyCoords p := by
  ext i
  fin_cases i
  · dsimp only [Fin.isValue, Fin.zero_eta]
    rw [rauzyCoords_def]
    exact (planeCoords_apply_zero_eq_inner _ _ _).trans (planeCoords_apply_zero _ _ _).symm
  · dsimp only [Fin.isValue, Fin.mk_one]
    rw [rauzyCoords_def]
    exact (planeCoords_apply_one_eq_inner _ _ _).trans (planeCoords_apply_one _ _ _).symm

/-- The kernel of `rauzyCoords` is `Submodule.span ℝ {rauzyEigenvector}`. -/
theorem rauzyCoords_eq_zero_iff_mem_span (p : EuclideanSpace ℝ (Fin 3)) :
    rauzyCoords p = 0 ↔ p ∈ Submodule.span ℝ {rauzyEigenvector} :=
  planeCoords_eq_zero_iff_mem_span rauzyEigenvector rauzyEigenvector_two_ne_zero p

private lemma int_mul_rauzyPisot_eq_int_false {a b : ℤ} (hb : b ≠ 0)
    (hab : (b : ℝ) * rauzyPisot = (a : ℝ)) : False := by
  have hg_pos : 0 < Int.gcd a b := Nat.pos_of_ne_zero fun hg ↦
    hb (Int.gcd_eq_zero_iff.mp hg).2
  obtain ⟨p, q, hpq_gcd, ha_eq, hb_eq⟩ := Int.exists_gcd_one hg_pos
  let g : ℤ := (Int.gcd a b : ℤ)
  have hg_ne : (g : ℝ) ≠ 0 := by
    dsimp only [g]
    exact Int.cast_ne_zero.mpr (Int.natCast_ne_zero.mpr hg_pos.ne')
  have hqp : (q : ℝ) * rauzyPisot = (p : ℝ) := by
    have h1 : ((q : ℝ) * (g : ℝ)) * rauzyPisot = (p : ℝ) * (g : ℝ) := by
      have ha' : (a : ℝ) = (p : ℝ) * (g : ℝ) := by exact_mod_cast ha_eq
      have hb' : (b : ℝ) = (q : ℝ) * (g : ℝ) := by exact_mod_cast hb_eq
      rw [← ha', ← hb', hab]
    exact mul_right_cancel₀ hg_ne (by linear_combination h1)
  have hcube_real :
      (p : ℝ) ^ 3 = (q : ℝ) * (p : ℝ) ^ 2 + (q : ℝ) ^ 2 * (p : ℝ) + (q : ℝ) ^ 3 := by
    calc
      (p : ℝ) ^ 3 = ((q : ℝ) * rauzyPisot) ^ 3 := by rw [hqp]
      _ = (q : ℝ) ^ 3 * rauzyPisot ^ 3 := by ring
      _ = (q : ℝ) ^ 3 * (rauzyPisot ^ 2 + rauzyPisot + 1) := by rw [rauzyPisot_cube_eq]
      _ = (q : ℝ) * ((q : ℝ) * rauzyPisot) ^ 2 +
            (q : ℝ) ^ 2 * ((q : ℝ) * rauzyPisot) + (q : ℝ) ^ 3 := by ring
      _ = (q : ℝ) * (p : ℝ) ^ 2 + (q : ℝ) ^ 2 * (p : ℝ) + (q : ℝ) ^ 3 := by rw [hqp]
  have hcube_int : p ^ 3 = q * p ^ 2 + q ^ 2 * p + q ^ 3 := by exact_mod_cast hcube_real
  have hq_dvd_p3 : q ∣ p ^ 3 := ⟨p ^ 2 + q * p + q ^ 2, by linarith⟩
  have hp_dvd_q3 : p ∣ q ^ 3 := ⟨p ^ 2 - q * p - q ^ 2, by linarith⟩
  have hqp_gcd : q.gcd p = 1 := (Int.gcd_comm p q) ▸ hpq_gcd
  have hp_dvd_q : p ∣ q := by
    have h1 : p ∣ q * (q * q) := by simpa [pow_succ, pow_zero, mul_one, mul_assoc] using hp_dvd_q3
    have h2 : p ∣ q * q := Int.dvd_of_dvd_mul_right_of_gcd_one h1 hpq_gcd
    exact Int.dvd_of_dvd_mul_right_of_gcd_one h2 hpq_gcd
  have hq_dvd_p : q ∣ p := by
    have h1 : q ∣ p * (p * p) := by simpa [pow_succ, pow_zero, mul_one, mul_assoc] using hq_dvd_p3
    have h2 : q ∣ p * p := Int.dvd_of_dvd_mul_right_of_gcd_one h1 hqp_gcd
    exact Int.dvd_of_dvd_mul_right_of_gcd_one h2 hqp_gcd
  have hp_dvd_one : p ∣ 1 := by simpa [hpq_gcd] using Int.dvd_coe_gcd (dvd_refl p) hp_dvd_q
  have hq_dvd_one : q ∣ 1 := by simpa [hqp_gcd] using Int.dvd_coe_gcd (dvd_refl q) hq_dvd_p
  have hp_sq : p ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hp_dvd_one) with rfl | rfl <;> ring
  have hq_sq : q ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hq_dvd_one) with rfl | rfl <;> ring
  have hsq_real : rauzyPisot ^ 2 = 1 := by
    have hsq := congr_arg (fun x : ℝ ↦ x ^ 2) hqp
    have hp2 : (p : ℝ) ^ 2 = 1 := by exact_mod_cast hp_sq
    have hq2 : (q : ℝ) ^ 2 = 1 := by exact_mod_cast hq_sq
    linear_combination hsq - rauzyPisot ^ 2 * hq2 + hp2
  nlinarith [one_lt_rauzyPisot]

/-- No nonzero integer vector lies in the span of `rauzyEigenvector`. -/
theorem not_mem_span_rauzyEigenvector_of_intVec {v : Fin 3 → ℤ}
    (hv : WithLp.toLp 2 (fun i ↦ (v i : ℝ)) ∈ Submodule.span ℝ {rauzyEigenvector}) :
    v = 0 := by
  rw [Submodule.mem_span_singleton] at hv
  obtain ⟨c, hc⟩ := hv
  have hc2 : c = (v 2 : ℝ) := by
    have h2 := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2) hc
    simpa [rauzyEigenvector_two] using h2
  have hc1 : (v 2 : ℝ) * rauzyPisot = (v 1 : ℝ) := by
    have h1 := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1) hc
    simpa [hc2, rauzyEigenvector_one] using h1
  by_cases hv2 : v 2 = 0
  · have hc0 : c = 0 := by simp [hc2, hv2]
    rw [hc0, zero_smul] at hc
    ext i
    have hi := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w i) hc.symm
    simp only [PiLp.zero_apply, Int.cast_eq_zero] at hi
    exact hi
  · exact False.elim (int_mul_rauzyPisot_eq_int_false hv2 hc1)

/-- An integer vector lies in `Submodule.span ℝ {rauzyEigenvector}` iff it is zero. -/
theorem mem_span_rauzyEigenvector_intVec_iff {v : Fin 3 → ℤ} :
    WithLp.toLp 2 (fun i ↦ (v i : ℝ)) ∈ Submodule.span ℝ {rauzyEigenvector} ↔ v = 0 :=
  ⟨not_mem_span_rauzyEigenvector_of_intVec, by
    rintro rfl
    have h0 : WithLp.toLp 2 (fun i : Fin 3 ↦ ((0 : Fin 3 → ℤ) i : ℝ)) = 0 := by
      ext i
      simp
    rw [h0]
    exact (Submodule.span ℝ {rauzyEigenvector}).zero_mem⟩

/-- `rauzyCoords` is injective on integer vectors `Fin 3 → ℤ`. -/
theorem rauzyCoords_intVec_injective :
    Function.Injective fun v : Fin 3 → ℤ ↦
      rauzyCoords (WithLp.toLp 2 (fun i ↦ (v i : ℝ))) := by
  intro v₁ v₂ h
  dsimp only at h
  have hsub : rauzyCoords (WithLp.toLp 2 (fun i ↦ ((v₁ - v₂) i : ℝ))) = 0 := by
    have hvec : WithLp.toLp 2 (fun i ↦ ((v₁ - v₂) i : ℝ)) =
        WithLp.toLp 2 (fun i ↦ (v₁ i : ℝ)) - WithLp.toLp 2 (fun i ↦ (v₂ i : ℝ)) := by
      ext i
      simp
    rw [hvec, map_sub, h, sub_self]
  rw [rauzyCoords_eq_zero_iff_mem_span] at hsub
  exact sub_eq_zero.mp (not_mem_span_rauzyEigenvector_of_intVec hsub)

end RauzyEigenvectorAndInjectivity

/-! ### 3. Rauzy points, 2D domains `R_n`, and uniqueness of length -/

section RauzyPointsAndDomains

/-- The `l`-th 2D Rauzy point `x_l`, obtained by projecting the word vector of the length-`l`
prefix of `tribonacciInf` via `rauzyCoords`. -/
noncomputable def rauzyPoint (l : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  rauzyCoords (wordVecReal (List.infPrefix tribonacciInf l))

/-- Definitional expansion of `rauzyPoint`. -/
theorem rauzyPoint_def (l : ℕ) :
    rauzyPoint l = rauzyCoords (wordVecReal (List.infPrefix tribonacciInf l)) := rfl

@[simp, grind =]
theorem rauzyPoint_zero : rauzyPoint 0 = 0 := by
  simp [rauzyPoint_def]

/-- Successor step for `rauzyPoint`. -/
theorem rauzyPoint_succ (l : ℕ) :
    rauzyPoint (l + 1) = rauzyPoint l + rauzyCoords (wordVecReal [tribonacciInf l]) := by
  simp only [rauzyPoint_def, List.infPrefix_succ, wordVecReal_append, map_add]

/-- The `tribonacciLen n`-th Rauzy point equals the projection of `tribonacciWord n`. -/
theorem rauzyPoint_tribonacciLen (n : ℕ) :
    rauzyPoint (tribonacciLen n) = rauzyCoords (wordVecReal (tribonacciWord n)) := by
  rw [rauzyPoint_def, infPrefix_tribonacciInf_tribonacciLen]

/-- The `n`-th finite 2D Rauzy domain `R_n` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def rauzyDomainAt2D (n : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  rauzyCoords '' pisotDomainAt sigma0 rauzyEigenvector n

/-- Definitional expansion of `rauzyDomainAt2D`. -/
theorem rauzyDomainAt2D_def (n : ℕ) :
    rauzyDomainAt2D n = rauzyCoords '' pisotDomainAt sigma0 rauzyEigenvector n := rfl

/-- The full 2D Rauzy set `R` (set of all Rauzy points) in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def rauzySet : Set (EuclideanSpace ℝ (Fin 2)) :=
  rauzyCoords '' pisotDomain sigma0 rauzyEigenvector

/-- Definitional expansion of `rauzySet`. -/
theorem rauzySet_def :
    rauzySet = rauzyCoords '' pisotDomain sigma0 rauzyEigenvector := rfl

/-- Characterization of membership in `rauzyDomainAt2D n` in terms of `rauzyPoint l`. -/
theorem mem_rauzyDomainAt2D_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ rauzyDomainAt2D n ↔ ∃ l ≤ tribonacciLen n, rauzyPoint l = x := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_pisotDomainAt_iff] at hy
    rcases hy with rfl | ⟨p, hp, rfl⟩
    · exact ⟨0, Nat.zero_le _, by simp⟩
    · have hp' := isPrefix_tribonacciWord_iff.mp hp
      refine ⟨p.length, hp'.1, ?_⟩
      rw [rauzyPoint_def, ← hp'.2, rauzyCoords_contractingProj]
  · rintro ⟨l, hl, rfl⟩
    refine ⟨contractingProj rauzyEigenvector (wordVecReal (List.infPrefix tribonacciInf l)),
      ?_, rauzyCoords_contractingProj _⟩
    exact mem_pisotDomainAt_iff.mpr (Or.inr ⟨List.infPrefix tribonacciInf l,
      infPrefix_tribonacciInf_isPrefix_tribonacciWord_iff.mpr hl, rfl⟩)

/-- Zero belongs to every `rauzyDomainAt2D n`. -/
theorem zero_mem_rauzyDomainAt2D (n : ℕ) : 0 ∈ rauzyDomainAt2D n :=
  mem_rauzyDomainAt2D_iff.mpr ⟨0, Nat.zero_le _, rauzyPoint_zero⟩

/-- The finite 2D Rauzy domains are nested: `m ≤ n → R_m ⊆ R_n`. -/
theorem rauzyDomainAt2D_mono {m n : ℕ} (h : m ≤ n) :
    rauzyDomainAt2D m ⊆ rauzyDomainAt2D n := by
  intro x hx
  obtain ⟨l, hl, rfl⟩ := mem_rauzyDomainAt2D_iff.mp hx
  exact mem_rauzyDomainAt2D_iff.mpr ⟨l, hl.trans (tribonacciLen_mono h), rfl⟩

/-- `rauzySet` is the union of all finite domains `rauzyDomainAt2D n`. -/
theorem rauzySet_eq_iUnion : rauzySet = ⋃ n : ℕ, rauzyDomainAt2D n := by
  rw [rauzySet_def, pisotDomain_def, Set.image_iUnion]
  rfl

/-- Characterization of membership in `rauzySet` in terms of `rauzyPoint l`. -/
theorem mem_rauzySet_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ rauzySet ↔ ∃ l : ℕ, rauzyPoint l = x := by
  rw [rauzySet_eq_iUnion, Set.mem_iUnion]
  constructor
  · rintro ⟨n, hx⟩
    obtain ⟨l, _, hl⟩ := mem_rauzyDomainAt2D_iff.mp hx
    exact ⟨l, hl⟩
  · rintro ⟨l, rfl⟩
    exact ⟨l, mem_rauzyDomainAt2D_iff.mpr ⟨l, le_tribonacciLen l, rfl⟩⟩

/-- Every Rauzy point `rauzyPoint l` belongs to `rauzySet`. -/
theorem rauzyPoint_mem_rauzySet (l : ℕ) : rauzyPoint l ∈ rauzySet :=
  mem_rauzySet_iff.mpr ⟨l, rfl⟩

/-- Zero belongs to `rauzySet`. -/
theorem zero_mem_rauzySet : 0 ∈ rauzySet :=
  mem_rauzySet_iff.mpr ⟨0, rauzyPoint_zero⟩

/-- Every finite domain `rauzyDomainAt2D n` is contained in `rauzySet`. -/
theorem rauzyDomainAt2D_subset_rauzySet (n : ℕ) : rauzyDomainAt2D n ⊆ rauzySet := by
  rw [rauzySet_eq_iUnion]
  exact Set.subset_iUnion _ n

/-- The sum of entries of `wordVec w` equals `w.length`. -/
theorem sum_wordVec_eq_length {d : ℕ} (w : List (Fin d)) :
    ∑ i : Fin d, wordVec w i = (w.length : ℤ) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [wordVec_cons, Pi.add_apply, Finset.sum_add_distrib, Pi.single_apply,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ih, List.length_cons, Nat.cast_add,
      Nat.cast_one]
    ring

/-- Distinct subword lengths produce distinct 2D Rauzy points. -/
theorem rauzyPoint_injective : Function.Injective rauzyPoint := by
  intro l₁ l₂ h
  simp only [rauzyPoint_def, wordVecReal_eq_toLp] at h
  have hvec := rauzyCoords_intVec_injective h
  have hsum := congr_arg (fun v : Fin 3 → ℤ ↦ ∑ i : Fin 3, v i) hvec
  simp only [sum_wordVec_eq_length, List.length_infPrefix, Int.natCast_inj] at hsum
  exact hsum

/-- The unique word length `L(x)` associated to a 2D Rauzy point `x`. -/
noncomputable def rauzyLength (x : EuclideanSpace ℝ (Fin 2)) : ℕ :=
  Classical.epsilon fun l ↦ rauzyPoint l = x

/-- Definitional expansion of `rauzyLength`. -/
theorem rauzyLength_def (x : EuclideanSpace ℝ (Fin 2)) :
    rauzyLength x = Classical.epsilon fun l ↦ rauzyPoint l = x := rfl

/-- For any `x ∈ rauzySet`, `rauzyPoint (rauzyLength x) = x`. -/
theorem rauzyPoint_rauzyLength {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ rauzySet) :
    rauzyPoint (rauzyLength x) = x :=
  Classical.epsilon_spec (mem_rauzySet_iff.mp hx)

/-- The length of `rauzyPoint l` is `l`. -/
@[simp]
theorem rauzyLength_rauzyPoint (l : ℕ) : rauzyLength (rauzyPoint l) = l :=
  rauzyPoint_injective (rauzyPoint_rauzyLength (rauzyPoint_mem_rauzySet l))

/-- The length of `0` is `0`. -/
@[simp]
theorem rauzyLength_zero : rauzyLength 0 = 0 := by
  rw [← rauzyPoint_zero, rauzyLength_rauzyPoint]

/-- Characterization of `rauzyLength x = l` for `x ∈ rauzySet`. -/
theorem rauzyLength_eq_iff {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ rauzySet) {l : ℕ} :
    rauzyLength x = l ↔ rauzyPoint l = x :=
  ⟨fun h ↦ h ▸ rauzyPoint_rauzyLength hx, fun h ↦ h ▸ rauzyLength_rauzyPoint l⟩

/-- `rauzyLength` is injective on `rauzySet`. -/
theorem rauzyLength_injOn_rauzySet : Set.InjOn rauzyLength rauzySet := by
  intro x hx y hy hxy
  rw [← rauzyPoint_rauzyLength hx, ← rauzyPoint_rauzyLength hy, hxy]

/-- Whenever `x`, `y`, and `x + y` lie in `rauzySet`, `rauzyLength (x + y) = ...`. -/
theorem rauzyLength_add {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ rauzySet) (hy : y ∈ rauzySet) (hxy : x + y ∈ rauzySet) :
    rauzyLength (x + y) = rauzyLength x + rauzyLength y := by
  let l₁ := rauzyLength x
  let l₂ := rauzyLength y
  let l₃ := rauzyLength (x + y)
  have h1 : rauzyPoint l₁ = x := rauzyPoint_rauzyLength hx
  have h2 : rauzyPoint l₂ = y := rauzyPoint_rauzyLength hy
  have h3 : rauzyPoint l₃ = x + y := rauzyPoint_rauzyLength hxy
  have hsum_lp :
      WithLp.toLp 2 (fun i ↦
        (((wordVec (List.infPrefix tribonacciInf l₁) +
          wordVec (List.infPrefix tribonacciInf l₂)) i : ℤ) : ℝ)) =
        WithLp.toLp 2 (fun i ↦ (wordVec (List.infPrefix tribonacciInf l₁) i : ℝ)) +
          WithLp.toLp 2 (fun i ↦ (wordVec (List.infPrefix tribonacciInf l₂) i : ℝ)) := by
    ext i
    simp
  have heq :
      rauzyCoords (WithLp.toLp 2 fun i ↦ ((wordVec (List.infPrefix tribonacciInf l₃)) i : ℝ)) =
        rauzyCoords (WithLp.toLp 2 fun i ↦
          (((wordVec (List.infPrefix tribonacciInf l₁) +
            wordVec (List.infPrefix tribonacciInf l₂)) i : ℤ) : ℝ)) := by
    rw [hsum_lp, map_add]
    have hp3 : rauzyPoint l₃ = rauzyPoint l₁ + rauzyPoint l₂ := by rw [h1, h2, h3]
    simpa only [rauzyPoint_def, wordVecReal_eq_toLp] using hp3
  have hvec := rauzyCoords_intVec_injective heq
  have hsum := congr_arg (fun v : Fin 3 → ℤ ↦ ∑ i : Fin 3, v i) hvec
  simp only [Pi.add_apply, Finset.sum_add_distrib, sum_wordVec_eq_length,
    List.length_infPrefix] at hsum
  exact_mod_cast hsum

/-- For `x ∈ rauzySet`, `x ∈ rauzyDomainAt2D n` iff `rauzyLength x ≤ tribonacciLen n`. -/
theorem mem_rauzyDomainAt2D_iff_rauzyLength_le {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ rauzySet) {n : ℕ} :
    x ∈ rauzyDomainAt2D n ↔ rauzyLength x ≤ tribonacciLen n := by
  rw [mem_rauzyDomainAt2D_iff]
  constructor
  · rintro ⟨l, hl, rfl⟩
    rwa [rauzyLength_rauzyPoint]
  · intro hle
    exact ⟨rauzyLength x, hle, rauzyPoint_rauzyLength hx⟩

/-- Membership in `rauzyDomainAt2D n` expressed via `rauzySet` and `rauzyLength`. -/
theorem mem_rauzyDomainAt2D_iff_mem_rauzySet_and_rauzyLength_le
    {x : EuclideanSpace ℝ (Fin 2)} {n : ℕ} :
    x ∈ rauzyDomainAt2D n ↔ x ∈ rauzySet ∧ rauzyLength x ≤ tribonacciLen n := by
  constructor
  · intro hx
    have hset := rauzyDomainAt2D_subset_rauzySet n hx
    exact ⟨hset, (mem_rauzyDomainAt2D_iff_rauzyLength_le hset).mp hx⟩
  · rintro ⟨hx, hle⟩
    exact (mem_rauzyDomainAt2D_iff_rauzyLength_le hx).mpr hle

/-- Adding `rauzyPoint (tribonacciLen n)` to `rauzyPoint l` with
`l ≤ tribonacciLen (n - 1) + tribonacciLen (n - 2)` yields `rauzyPoint (tribonacciLen n + l)`. -/
theorem rauzyPoint_add_tribonacciLen {n l : ℕ} (hn : 2 ≤ n)
    (hl : l ≤ tribonacciLen (n - 1) + tribonacciLen (n - 2)) :
    rauzyPoint l + rauzyPoint (tribonacciLen n) = rauzyPoint (tribonacciLen n + l) := by
  have hlen_sum := tribonacciLen_succ_eq_add_pair hn
  have hle_succ : l ≤ tribonacciLen (n + 1) := by omega
  have hp : List.infPrefix tribonacciInf l <+: tribonacciWord (n + 1) :=
    infPrefix_tribonacciInf_isPrefix_tribonacciWord_iff.mpr hle_succ
  have hpref : tribonacciWord n ++ List.infPrefix tribonacciInf l <+: tribonacciWord (n + 1) :=
    tribonacciWord_append_prefix_isPrefix hn hp (by simpa using hl)
  have hinf : List.infPrefix tribonacciInf (tribonacciLen n + l) =
      tribonacciWord n ++ List.infPrefix tribonacciInf l := by
    have h := (isPrefix_tribonacciWord_iff.mp hpref).2
    simpa [List.length_append, tribonacciLen_def] using h.symm
  simp only [rauzyPoint_def]
  rw [hinf, wordVecReal_append, map_add, ← rauzyPoint_tribonacciLen,
    ← rauzyPoint_def, ← rauzyPoint_def, add_comm]

/-- For any `l < tribonacciLen n`, adding `rauzyPoint (tribonacciLen n)` to `rauzyPoint l` yields
`rauzyPoint (tribonacciLen n + l)`. -/
theorem rauzyPoint_add_tribonacciLen_of_lt {n l : ℕ} (hl : l < tribonacciLen n) :
    rauzyPoint l + rauzyPoint (tribonacciLen n) = rauzyPoint (tribonacciLen n + l) := by
  match n with
  | 0 =>
    rw [tribonacciLen_zero] at hl
    obtain rfl : l = 0 := by omega
    simp
  | 1 =>
    rw [tribonacciLen_one] at hl
    have hl_cases : l = 0 ∨ l = 1 := by omega
    rcases hl_cases with rfl | rfl
    · simp
    · have hinf1 : List.infPrefix tribonacciInf 1 = [0] := by simp
      have hinf2 : List.infPrefix tribonacciInf 2 = [0, 1] := by
        simpa [tribonacciLen_one, tribonacciWord_one] using
          infPrefix_tribonacciInf_tribonacciLen 1
      have hp3 : ([0, 1, 0] : List (Fin 3)) <+: tribonacciWord 2 := by decide
      have hinf3 : List.infPrefix tribonacciInf 3 = [0, 1, 0] := by
        simpa using (isPrefix_tribonacciWord_iff.mp hp3).2.symm
      rw [tribonacciLen_one]
      simp only [rauzyPoint_def]
      rw [hinf1, hinf2, show 2 + 1 = 3 by decide, hinf3,
        show ([0, 1, 0] : List (Fin 3)) = [0, 1] ++ [0] from rfl,
        wordVecReal_append, map_add, add_comm]
  | 2 =>
    rw [tribonacciLen_two] at hl
    exact rauzyPoint_add_tribonacciLen (n := 2) (by decide)
      (by simp only [Nat.reduceSub, tribonacciLen_one, tribonacciLen_zero]; omega)
  | m + 3 =>
    by_cases hle : l ≤ tribonacciLen (m + 2) + tribonacciLen (m + 1)
    · exact rauzyPoint_add_tribonacciLen (n := m + 3) (by omega)
        (by simpa only [show m + 3 - 1 = m + 2 by omega,
          show m + 3 - 2 = m + 1 by omega] using hle)
    · have hlt : tribonacciLen (m + 2) + tribonacciLen (m + 1) < l := Nat.lt_of_not_le hle
      let l' : ℕ := l - (tribonacciLen (m + 2) + tribonacciLen (m + 1))
      have hl_eq : l = tribonacciLen (m + 2) + tribonacciLen (m + 1) + l' := by
        dsimp only [l']
        omega
      have hlen3 := tribonacciLen_succ_succ_succ m
      have hlen4 := tribonacciLen_succ_succ_succ (m + 1)
      have hl'_lt : l' < tribonacciLen m := by
        dsimp only [l']
        omega
      have htl_eq : tribonacciLen (m + 3) + l = tribonacciLen (m + 4) + l' := by
        have h4 : m + 4 = m + 1 + 3 := by omega
        have h3 : m + 1 + 2 = m + 3 := by omega
        have h2 : m + 1 + 1 = m + 2 := by omega
        rw [h4, hlen4, h3, h2]
        omega
      let w : List (Fin 3) :=
        (tribonacciWord (m + 2) ++ tribonacciWord (m + 1)) ++ List.infPrefix tribonacciInf l'
      have hp' : List.infPrefix tribonacciInf l' <+: tribonacciWord m :=
        infPrefix_tribonacciInf_isPrefix_tribonacciWord_iff.mpr hl'_lt.le
      have hw_pref : w <+: tribonacciWord (m + 3) := by
        rw [tribonacciWord_succ_succ_succ m]
        rcases hp' with ⟨t, ht⟩
        exact ⟨t, by simp [w, ← ht, List.append_assoc]⟩
      have hw_len : w.length = l := by
        simp only [w, List.length_append, List.length_infPrefix, ← tribonacciLen_def]
        exact hl_eq.symm
      have hinf_l : List.infPrefix tribonacciInf l = w := by
        have h := (isPrefix_tribonacciWord_iff.mp hw_pref).2
        rw [hw_len] at h
        exact h.symm
      have hrl :
          rauzyPoint l =
            rauzyPoint (tribonacciLen (m + 2)) + rauzyPoint (tribonacciLen (m + 1)) +
              rauzyPoint l' := by
        simp only [rauzyPoint_def]
        rw [hinf_l]
        simp only [w, wordVecReal_append, map_add, ← rauzyPoint_def, ← rauzyPoint_tribonacciLen]
      have hw4 :
          tribonacciWord (m + 4) =
            (tribonacciWord (m + 3) ++ tribonacciWord (m + 2)) ++ tribonacciWord (m + 1) := by
        have h := tribonacciWord_succ_succ_succ (m + 1)
        rw [show m + 1 + 3 = m + 4 by omega, show m + 1 + 2 = m + 3 by omega,
          show m + 1 + 1 = m + 2 by omega] at h
        exact h
      have hr4 :
          rauzyPoint (tribonacciLen (m + 4)) =
            rauzyPoint (tribonacciLen (m + 3)) + rauzyPoint (tribonacciLen (m + 2)) +
              rauzyPoint (tribonacciLen (m + 1)) := by
        rw [rauzyPoint_tribonacciLen (m + 4), hw4, wordVecReal_append, wordVecReal_append,
          map_add, map_add, ← rauzyPoint_tribonacciLen, ← rauzyPoint_tribonacciLen,
          ← rauzyPoint_tribonacciLen]
      have hl'_le : l' ≤ tribonacciLen (m + 4 - 1) + tribonacciLen (m + 4 - 2) := by
        have hm_le : tribonacciLen m ≤ tribonacciLen (m + 3) := tribonacciLen_mono (by omega)
        rw [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
        omega
      have hadd := rauzyPoint_add_tribonacciLen (n := m + 4) (by omega) hl'_le
      calc
        rauzyPoint l + rauzyPoint (tribonacciLen (m + 3))
            = (rauzyPoint (tribonacciLen (m + 2)) + rauzyPoint (tribonacciLen (m + 1)) +
                rauzyPoint l') + rauzyPoint (tribonacciLen (m + 3)) := by rw [hrl]
        _ = rauzyPoint l' +
              (rauzyPoint (tribonacciLen (m + 3)) + rauzyPoint (tribonacciLen (m + 2)) +
                rauzyPoint (tribonacciLen (m + 1))) := by
              simp only [add_left_comm, add_comm]
        _ = rauzyPoint l' + rauzyPoint (tribonacciLen (m + 4)) := by rw [hr4]
        _ = rauzyPoint (tribonacciLen (m + 4) + l') := hadd
        _ = rauzyPoint (tribonacciLen (m + 3) + l) := by rw [htl_eq]

/-- If `2 ≤ n` and `x ∈ rauzySet` satisfies
`rauzyLength x ≤ tribonacciLen (n - 1) + tribonacciLen (n - 2)`, then
`x + rauzyPoint (tribonacciLen n)` lies in `rauzyDomainAt2D (n + 1)`. -/
theorem add_rauzyPoint_tribonacciLen_mem_rauzyDomainAt2D {n : ℕ} (hn : 2 ≤ n)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ rauzySet)
    (hlen : rauzyLength x ≤ tribonacciLen (n - 1) + tribonacciLen (n - 2)) :
    x + rauzyPoint (tribonacciLen n) ∈ rauzyDomainAt2D (n + 1) := by
  have hlen_sum := tribonacciLen_succ_eq_add_pair hn
  have heq : x + rauzyPoint (tribonacciLen n) =
      rauzyPoint (tribonacciLen n + rauzyLength x) := by
    calc
      x + rauzyPoint (tribonacciLen n)
          = rauzyPoint (rauzyLength x) + rauzyPoint (tribonacciLen n) := by
            rw [rauzyPoint_rauzyLength hx]
      _ = rauzyPoint (tribonacciLen n + rauzyLength x) :=
            rauzyPoint_add_tribonacciLen hn hlen
  rw [heq]
  exact mem_rauzyDomainAt2D_iff.mpr ⟨tribonacciLen n + rauzyLength x, by omega, rfl⟩

/-- If `2 ≤ n` and `x ∈ rauzySet` satisfies
`rauzyLength x ≤ tribonacciLen (n - 1) + tribonacciLen (n - 2)`, then
`x + rauzyPoint (tribonacciLen n)` belongs to `rauzySet`. -/
theorem add_rauzyPoint_tribonacciLen_mem_rauzySet {n : ℕ} (hn : 2 ≤ n)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ rauzySet)
    (hlen : rauzyLength x ≤ tribonacciLen (n - 1) + tribonacciLen (n - 2)) :
    x + rauzyPoint (tribonacciLen n) ∈ rauzySet :=
  rauzyDomainAt2D_subset_rauzySet (n + 1)
    (add_rauzyPoint_tribonacciLen_mem_rauzyDomainAt2D hn hx hlen)

end RauzyPointsAndDomains

end Papers.arxiv_2308_10213
