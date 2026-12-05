module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leilei Yu, Yunghsiang S. Han, Jiasheng
   Yuan, Zhongpei Zhang, "Variant Codes Based on A Special Polynomial Ring and Their Fast
   Computations", arXiv:2310.08271 (v1), https://arxiv.org/abs/2310.08271v1, DOI:
   https://doi.org/10.1109/TCOMM.2024.3383849. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08271.CauchyConstruction
public import Papers.arxiv_2310_08271.Constructions
public import Papers.arxiv_2310_08271.Defs
public import Papers.arxiv_2310_08271.FastSyndrome
public import Papers.arxiv_2310_08271.MinIrredFactors

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime
import Papers.arxiv_2310_08271.SquareBlockRank

/-!
# Proof-Step Errata, Sharp Repairs, and Joint Non-Vacuity Witnesses (`p = 5`)

This module formalizes counterexamples and sharp repairs for two proof-step discrepancies in
Yu, Han, Yuan, and Zhang (`arXiv:2310.08271v1`, `main_arxiv.tex:933, 989-1000`), together with
joint non-vacuity witnesses on the intended domain (`p = 5`, $\lambda = 4$) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Construction 2 proof-step erratum (`main_arxiv.tex:933`)**:
  `erratum_cons2_gcd_last_discrepancy` and `sharp_cons2_gcd_nonzero` show that at $j = 0$,
  $h_0' = 0$ gives $h_0^i = 0$ so $\gcd(h_0^i, x^m + 1) = x^m + 1 \ne x^\tau + 1$ (and literally
  $h_i^0 = 1$ gives $\gcd(h_i^0, x^m + 1) = 1 \ne x^\tau + 1$), whereas $\gcd(h_j^i, x^m + 1) =
  x^\tau + 1$ holds for all $j \ne 0$, which still suffices for Condition `2')` of Theorem 2.
* **Construction 3 proof-step erratum (`main_arxiv.tex:989-1000`)**:
  `erratum_cons3_cube_discrepancy`, `erratum_cons3_sum_discrepancy`, and
  `erratum_cons3_pairSum_discrepancy` disprove the three displayed determinant identities at
  $p = 5, \tau = 1, n_1 = 1, w = 1$ when $h'_{n-1} = 0$ is substituted, while
  `sharp_cons3_cube_last`, `sharp_cons3_sum_last`, and `sharp_cons3_pairSum_last` record the
  exact identities when $j = n - 1$ or $k = n - 1$.
* **Joint non-vacuity (`p = 5`)**: `minIrredDeg_five` establishes `minIrredDeg 5 = 4`,
  `nonvacuity_constructions_five` witnesses Constructions 1, 2, `r = 3` V-ESIP, and 3 jointly at
  `p = 5, τ = 2`, and `nonvacuity_fastSyndrome_five` witnesses the fast syndrome algorithms and
  asymptotic XOR complexity limits.

## Main declarations

* `Papers.arxiv_2310_08271.erratum_cons2_gcd_last_discrepancy`,
  `Papers.arxiv_2310_08271.sharp_cons2_gcd_nonzero`
* `Papers.arxiv_2310_08271.sharp_cons3_cube_last`,
  `Papers.arxiv_2310_08271.sharp_cons3_sum_last`,
  `Papers.arxiv_2310_08271.sharp_cons3_pairSum_last`,
  `Papers.arxiv_2310_08271.erratum_cons3_cube_discrepancy`,
  `Papers.arxiv_2310_08271.erratum_cons3_sum_discrepancy`,
  `Papers.arxiv_2310_08271.erratum_cons3_pairSum_discrepancy`
* `Papers.arxiv_2310_08271.minIrredDeg_five`,
  `Papers.arxiv_2310_08271.nonvacuity_constructions_five`,
  `Papers.arxiv_2310_08271.nonvacuity_fastSyndrome_five`

## Source correspondence

* `main_arxiv.tex` (`arXiv:2310.08271v1`, lines 853, 933,
  989–1000).

## Formalization Notes

* Documents and disproves the two proof-step discrepancies at `main_arxiv.tex:933` and
  `main_arxiv.tex:989-1000`; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2310_08271

open Finset Filter Polynomial
open scoped Matrix Topology

/-! ### Construction 2 proof-step erratum (`main_arxiv.tex:933`) & sharp repair -/

/-- **Construction 2 proof-step erratum (`main_arxiv.tex:933`)**: under all standing hypotheses
($p = 5 > 1$ odd, $\tau = 2$, $n_0 = 2$, $r = 2$, $i = 1, j = 0, k = 1$), the proof claims
$\gcd(h_i^j, x^m + 1) = x^\tau + 1$; at $j = 0$, both the intended entry $h_0^1 = 0$ (whose
$\gcd$ with $x^{10} + 1$ is $x^{10} + 1$) and the literal expression $h_1^0 = 1$ (whose $\gcd$ with
$x^{10} + 1$ is $1$) fail to have $\gcd$ equal to $x^2 + 1$. -/
theorem erratum_cons2_gcd_last_discrepancy :
    let _ : NeZero (5 * 2) := ⟨by decide⟩
    (gcd (auxToPoly (5 * 2) (vandermondeETBRNode (5 * 2) 2 0 ^ 1)) (X ^ (5 * 2) + 1) ≠
      X ^ 2 + 1) ∧
    (gcd (auxToPoly (5 * 2) (vandermondeETBRNode (5 * 2) 2 1 ^ 0)) (X ^ (5 * 2) + 1) ≠
      X ^ 2 + 1) := by
  let _ : NeZero (5 * 2) := ⟨by decide⟩
  constructor
  · have h0 : vandermondeETBRNode (5 * 2) 2 0 ^ 1 = 0 := by
      simp [vandermondeETBRNode_def]
    rw [h0, map_zero, gcd_zero_left, normalize_poly_zmod_two]
    intro heq
    have hc := congrArg (fun f : (ZMod 2)[X] ↦ f.natDegree) heq
    have h10 : (X ^ (5 * 2) + 1 : (ZMod 2)[X]).natDegree = 10 := by compute_degree!
    have h2 : (X ^ 2 + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
    omega
  · have h1 : vandermondeETBRNode (5 * 2) 2 1 ^ 0 = 1 := pow_zero _
    rw [h1, auxToPoly_one (5 * 2) (by decide), gcd_one_left]
    intro heq
    have hc := congrArg (fun f : (ZMod 2)[X] ↦ f.natDegree) heq
    have h0 : (1 : (ZMod 2)[X]).natDegree = 0 := natDegree_one
    have h2 : (X ^ 2 + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
    omega

/-- **Sharp repair for Construction 2's proof (`main_arxiv.tex:933`)**: for all $1 \le i < r$,
$\gcd(h_j^i, x^{p\tau} + 1) = x^\tau + 1$ holds whenever $j \ne 0$, and for any distinct
$0 \le j, k < 2^{n_0}$ Condition `2')` of Theorem 2 holds via the nonzero column. -/
theorem sharp_cons2_gcd_nonzero {p τ s r n₀ : ℕ}
    (hp1 : 1 < p) (hp_odd : Odd p) (hτ : τ = 2 ^ s) (hn₀ : n₀ ≤ minIrredDeg p)
    {i : Fin r} (hi : 1 ≤ i.1) {j k : Fin (2 ^ n₀)} (hjk : j ≠ k) :
    let _ : NeZero (p * τ) :=
      ⟨Nat.mul_ne_zero (by omega) (by rw [hτ]; exact (Nat.two_pow_pos s).ne')⟩
    (j.1 ≠ 0 →
      gcd (auxToPoly (p * τ) (vandermondeETBRNode (p * τ) τ j.1 ^ i.1)) (X ^ (p * τ) + 1) =
        X ^ τ + 1) ∧
    (gcd (auxToPoly (p * τ) (vandermondeETBRNode (p * τ) τ j.1 ^ i.1)) (X ^ (p * τ) + 1) =
        X ^ τ + 1 ∨
      gcd (auxToPoly (p * τ) (vandermondeETBRNode (p * τ) τ j.1 ^ i.1 +
          vandermondeETBRNode (p * τ) τ k.1 ^ i.1)) (X ^ (p * τ) + 1) = X ^ τ + 1) := by
  subst hτ
  have hτ_pos : 0 < 2 ^ s := Nat.two_pow_pos s
  let _ : NeZero (p * 2 ^ s) := ⟨Nat.mul_ne_zero (by omega) hτ_pos.ne'⟩
  have hnz_gcd : ∀ t : Fin (2 ^ n₀), t.1 ≠ 0 →
      gcd (auxToPoly (p * 2 ^ s) (vandermondeETBRNode (p * 2 ^ s) (2 ^ s) t.1 ^ i.1))
        (X ^ (p * 2 ^ s) + 1) = X ^ (2 ^ s) + 1 := by
    intro t ht0
    rw [vandermondeETBRNode_def, ← map_pow, mul_pow, map_mul]
    refine gcd_auxToPoly_mul_one_add_X_pow_eq hp_odd hτ_pos hi ?_
    rw [modBaseRingHom_mk, map_pow]
    refine IsUnit.pow i.1 (isUnit_basePolyMk_of_degree_lt_minIrredDeg ?_ ?_)
    · intro h0
      exact ht0 (binarySubsetPoly_injective (h0.trans binarySubsetPoly_zero.symm))
    · exact lt_of_lt_of_le (degree_binarySubsetPoly_lt t.2) (WithBot.coe_le_coe.mpr hn₀)
  refine ⟨hnz_gcd j, ?_⟩
  by_cases hj0 : j.1 = 0
  · right
    have hk0 : k.1 ≠ 0 := fun h ↦ hjk (Fin.ext (hj0.trans h.symm))
    have h0 : vandermondeETBRNode (p * 2 ^ s) (2 ^ s) j.1 ^ i.1 = 0 := by
      simp [vandermondeETBRNode_def, hj0, zero_pow (by omega : i.1 ≠ 0)]
    rw [h0, zero_add]
    exact hnz_gcd k hk0
  · left
    exact hnz_gcd j hj0

/-! ### Construction 3 proof-step errata (`main_arxiv.tex:989-1000`) & sharp repairs -/

/-- Sharp identity for the third-power determinant factor (`main_arxiv.tex:992-993`) when $j = n-1$
($h_{n-1} = 0$): $h_i^3 + h_{n-1}^3 = (h'_i + x^w)^3 (1 + x^\tau)^3$. -/
theorem sharp_cons3_cube_last {m τ n₁ w : ℕ} {i : Fin (2 ^ n₁ + 1)} (hi : i.1 < 2 ^ n₁) :
    vandermondeESIP4Node m τ n₁ w i ^ 3 +
        vandermondeESIP4Node m τ n₁ w ⟨2 ^ n₁, Nat.lt_succ_self _⟩ ^ 3 =
      Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X]))
        ((binarySubsetPoly i.1 + X ^ w) ^ 3 * (1 + X ^ τ) ^ 3) := by
  rw [vandermondeESIP4Node_of_lt _ _ _ _ hi,
    vandermondeESIP4Node_of_ge _ _ _ _ (by dsimp only; omega),
    zero_pow (by decide), add_zero, ← map_pow, mul_pow]

/-- Sharp identity for the linear sum (`main_arxiv.tex:994`) when $k = n - 1$ ($h_{n-1} = 0$):
$h_i + h_j + h_{n-1} = (1 + x^\tau)(h'_i + h'_j)$. -/
theorem sharp_cons3_sum_last {m τ n₁ w : ℕ} {i j : Fin (2 ^ n₁ + 1)}
    (hi : i.1 < 2 ^ n₁) (hj : j.1 < 2 ^ n₁) :
    vandermondeESIP4Node m τ n₁ w i + vandermondeESIP4Node m τ n₁ w j +
        vandermondeESIP4Node m τ n₁ w ⟨2 ^ n₁, Nat.lt_succ_self _⟩ =
      Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X]))
        ((1 + X ^ τ) * (binarySubsetPoly i.1 + binarySubsetPoly j.1)) := by
  rw [vandermondeESIP4Node_of_lt _ _ _ _ hi, vandermondeESIP4Node_of_lt _ _ _ _ hj,
    vandermondeESIP4Node_of_ge _ _ _ _ (by dsimp only; omega), add_zero, ← map_add]
  congr 1
  have h2w : (X ^ w : (ZMod 2)[X]) + X ^ w = 0 := CharTwo.add_self_eq_zero _
  linear_combination (1 + X ^ τ) * h2w

/-- Sharp identity for the quadratic symmetric sum (`main_arxiv.tex:995-997`) when $k = n - 1$
($h_{n-1} = 0$): $h_i h_j + h_i h_{n-1} + h_j h_{n-1} = (1 + x^\tau)^2 (h'_i + x^w)(h'_j + x^w)$. -/
theorem sharp_cons3_pairSum_last {m τ n₁ w : ℕ} {i j : Fin (2 ^ n₁ + 1)}
    (hi : i.1 < 2 ^ n₁) (hj : j.1 < 2 ^ n₁) :
    vandermondeESIP4Node m τ n₁ w i * vandermondeESIP4Node m τ n₁ w j +
        vandermondeESIP4Node m τ n₁ w i *
          vandermondeESIP4Node m τ n₁ w ⟨2 ^ n₁, Nat.lt_succ_self _⟩ +
        vandermondeESIP4Node m τ n₁ w j *
          vandermondeESIP4Node m τ n₁ w ⟨2 ^ n₁, Nat.lt_succ_self _⟩ =
      Ideal.Quotient.mk (Ideal.span ({X ^ m + 1} : Set (ZMod 2)[X]))
        ((1 + X ^ τ) ^ 2 * ((binarySubsetPoly i.1 + X ^ w) * (binarySubsetPoly j.1 + X ^ w))) := by
  rw [vandermondeESIP4Node_of_lt _ _ _ _ hi, vandermondeESIP4Node_of_lt _ _ _ _ hj,
    vandermondeESIP4Node_of_ge _ _ _ _ (by dsimp only; omega),
    mul_zero, mul_zero, add_zero, add_zero, ← map_mul]
  congr 1; ring

private lemma basePolyMk_ne_zero_of_degree_lt {p τ : ℕ}
    {f : (ZMod 2)[X]} (hf0 : f ≠ 0) (hf_deg : f.degree < (allOneStepPoly p τ).degree) :
    basePolyMk p τ f ≠ 0 := by
  intro h0
  rw [basePolyMk_def] at h0
  change Ideal.Quotient.mk _ f = 0 at h0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
  exact absurd (degree_le_of_dvd h0 hf0) (not_le_of_gt hf_deg)

/-- **Construction 3 proof-step erratum 1 (`main_arxiv.tex:989-993`)**: at $p = 5, \tau = 1,
n_1 = 1, w = 1, i = 1, j = 2 = n - 1$, setting $h'_{n-1} = 0$ makes the displayed formula for
$h_1^3 + h_2^3$ fail both in $\mathbb{R}_{5,1}$ and in $\mathbb{R} = \mathbb{F}_2[x]/\langle x^5 +
1\rangle$. -/
theorem erratum_cons3_cube_discrepancy :
    let h₁ := vandermondeESIP4Node 5 1 1 1 1
    let h₂ := vandermondeESIP4Node 5 1 1 1 2
    let h₁' := binarySubsetPoly 1
    let rhsPoly : (ZMod 2)[X] :=
      ((h₁' + X ^ 1) * (1 + X ^ 1)) * (1 + X ^ 1) ^ 2 * (h₁' ^ 2 + h₁' * X ^ 1 + X ^ 2)
    (h₁ ^ 3 + h₂ ^ 3 ≠
      Ideal.Quotient.mk (Ideal.span ({X ^ 5 + 1} : Set (ZMod 2)[X])) rhsPoly) ∧
    (modBaseRingHom 5 1 (h₁ ^ 3 + h₂ ^ 3) ≠ basePolyMk 5 1 rhsPoly) := by
  dsimp only
  have hdiff : modBaseRingHom 5 1 (vandermondeESIP4Node 5 1 1 1 1 ^ 3 +
      vandermondeESIP4Node 5 1 1 1 2 ^ 3) ≠
      basePolyMk 5 1 (((binarySubsetPoly 1 + X ^ 1) * (1 + X ^ 1)) * (1 + X ^ 1) ^ 2 *
        (binarySubsetPoly 1 ^ 2 + binarySubsetPoly 1 * X ^ 1 + X ^ 2)) := by
    rw [vandermondeESIP4Node_of_lt _ _ _ _ (by decide),
      vandermondeESIP4Node_of_ge _ _ _ _ (by decide),
      zero_pow (by decide), add_zero, ← map_pow, modBaseRingHom_mk]
    have hb1 : binarySubsetPoly 1 = 1 := by simpa using binarySubsetPoly_two_pow 0
    simp only [Fin.val_one, hb1]
    intro heq
    have hsub : (((1 + X ^ 1) * (1 + X ^ 1) : (ZMod 2)[X]) ^ 3) -
        (((1 + X ^ 1) * (1 + X ^ 1)) * (1 + X ^ 1) ^ 2 *
          ((1 : (ZMod 2)[X]) ^ 2 + 1 * X ^ 1 + X ^ 2)) =
        X ^ 5 + X := by
      have h2 : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
      simp only [pow_one, one_mul]
      have hsq : ((1 + X : (ZMod 2)[X]) * (1 + X)) = 1 + X ^ 2 := by
        linear_combination h2 * X
      have h4 : ((1 + X : (ZMod 2)[X]) ^ 2) = 1 + X ^ 2 := by
        linear_combination h2 * X
      rw [hsq, h4]
      linear_combination -(h2 * X ^ 5) - h2 * X ^ 3 - h2 * X
    have hmod_zero : basePolyMk 5 1 (X ^ 5 + X) = 0 := by
      rw [← hsub, map_sub, heq, sub_self]
    have h5 : basePolyMk 5 1 (X ^ 5 + 1) = 0 := by
      rw [basePolyMk_def, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
        Ideal.mem_span_singleton]
      exact ⟨X + 1, by rw [← mul_allOneStepPoly 5 1, pow_one, mul_comm]⟩
    have heq_rem : basePolyMk 5 1 (X ^ 5 + X) = basePolyMk 5 1 (X + 1) := by
      have : (X ^ 5 + X : (ZMod 2)[X]) = (X ^ 5 + 1) + (X + 1) := by
        have h2 : (1 + 1 : (ZMod 2)[X]) = 0 := CharTwo.add_self_eq_zero 1
        linear_combination -h2
      rw [this, map_add, h5, zero_add]
    rw [hmod_zero] at heq_rem
    refine basePolyMk_ne_zero_of_degree_lt (p := 5) (τ := 1) ?_ ?_ heq_rem.symm
    · intro h0
      have hc := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 0) h0; simp at hc
    · rw [degree_allOneStepPoly (by decide) (by decide)]
      refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
      · rw [degree_X]; exact WithBot.coe_lt_coe.mpr (by decide)
      · rw [degree_one]; exact WithBot.coe_lt_coe.mpr (by decide)
  refine ⟨fun h ↦ hdiff ?_, hdiff⟩
  have hc := congrArg (modBaseRingHom 5 1) h
  change modBaseRingHom 5 1 (vandermondeESIP4Node 5 1 1 1 1 ^ 3 +
      vandermondeESIP4Node 5 1 1 1 2 ^ 3) =
    modBaseRingHom 5 1 (Ideal.Quotient.mk (Ideal.span ({X ^ (5 * 1) + 1} : Set (ZMod 2)[X]))
      (((binarySubsetPoly 1 + X ^ 1) * (1 + X ^ 1)) * (1 + X ^ 1) ^ 2 *
        (binarySubsetPoly 1 ^ 2 + binarySubsetPoly 1 * X ^ 1 + X ^ 2))) at hc
  rwa [modBaseRingHom_mk] at hc

/-- **Construction 3 proof-step erratum 2 (`main_arxiv.tex:994`)**: at $p = 5, \tau = 1, n_1 = 1,
w = 1, (i, j, k) = (0, 1, 2)$, setting $h'_2 = 0$ makes $h_0 + h_1 + h_2 = (1 + x)(h'_0 + h'_1 +
h'_2 + x)$ fail both in $\mathbb{R}_{5,1}$ and in $\mathbb{R}$. -/
theorem erratum_cons3_sum_discrepancy :
    let h₀ := vandermondeESIP4Node 5 1 1 1 0
    let h₁ := vandermondeESIP4Node 5 1 1 1 1
    let h₂ := vandermondeESIP4Node 5 1 1 1 2
    let rhsPoly : (ZMod 2)[X] := (1 + X ^ 1) * (binarySubsetPoly 0 + binarySubsetPoly 1 + X ^ 1)
    (h₀ + h₁ + h₂ ≠ Ideal.Quotient.mk (Ideal.span ({X ^ 5 + 1} : Set (ZMod 2)[X])) rhsPoly) ∧
    (modBaseRingHom 5 1 (h₀ + h₁ + h₂) ≠ basePolyMk 5 1 rhsPoly) := by
  have hdiff : modBaseRingHom 5 1 (vandermondeESIP4Node 5 1 1 1 0 +
      vandermondeESIP4Node 5 1 1 1 1 + vandermondeESIP4Node 5 1 1 1 2) ≠
      basePolyMk 5 1 ((1 + X ^ 1) * (binarySubsetPoly 0 + binarySubsetPoly 1 + X ^ 1)) := by
    rw [vandermondeESIP4Node_of_lt _ _ _ _ (by decide),
      vandermondeESIP4Node_of_lt _ _ _ _ (by decide),
      vandermondeESIP4Node_of_ge _ _ _ _ (by decide), add_zero, ← map_add, modBaseRingHom_mk]
    have hb0 : binarySubsetPoly 0 = 0 := binarySubsetPoly_zero
    have hb1 : binarySubsetPoly 1 = 1 := by simpa using binarySubsetPoly_two_pow 0
    simp only [Fin.val_zero, Fin.val_one, hb0, hb1]
    intro heq
    have hsub : ((0 + X ^ 1) * (1 + X ^ 1) + (1 + X ^ 1) * (1 + X ^ 1) : (ZMod 2)[X]) -
        ((1 + X ^ 1) * (0 + 1 + X ^ 1)) = X ^ 2 + X := by ring
    have hmod_zero : basePolyMk 5 1 (X ^ 2 + X) = 0 := by
      rw [← hsub, map_sub, heq, sub_self]
    refine basePolyMk_ne_zero_of_degree_lt (p := 5) (τ := 1) ?_ ?_ hmod_zero
    · intro h0
      have hc := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 1) h0; simp at hc
    · rw [degree_allOneStepPoly (by decide) (by decide)]
      refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
      · rw [degree_X_pow]; exact WithBot.coe_lt_coe.mpr (by decide)
      · rw [degree_X]; exact WithBot.coe_lt_coe.mpr (by decide)
  refine ⟨fun h ↦ hdiff ?_, hdiff⟩
  have hc := congrArg (modBaseRingHom 5 1) h
  change modBaseRingHom 5 1 (vandermondeESIP4Node 5 1 1 1 0 +
      vandermondeESIP4Node 5 1 1 1 1 + vandermondeESIP4Node 5 1 1 1 2) =
    modBaseRingHom 5 1 (Ideal.Quotient.mk (Ideal.span ({X ^ (5 * 1) + 1} : Set (ZMod 2)[X]))
      ((1 + X ^ 1) * (binarySubsetPoly 0 + binarySubsetPoly 1 + X ^ 1))) at hc
  rwa [modBaseRingHom_mk] at hc

/-- **Construction 3 proof-step erratum 3 (`main_arxiv.tex:995-997`)**: at $p = 5, \tau = 1,
n_1 = 1, w = 1, (i, j, k) = (0, 1, 2)$, setting $h'_2 = 0$ makes $h_0 h_1 + h_0 h_2 + h_1 h_2 =
(1 + x)^2 (h'_0 h'_1 + h'_0 h'_2 + h'_1 h'_2 + x^2)$ fail both in $\mathbb{R}_{5,1}$ and in
$\mathbb{R}$. -/
theorem erratum_cons3_pairSum_discrepancy :
    let h₀ := vandermondeESIP4Node 5 1 1 1 0
    let h₁ := vandermondeESIP4Node 5 1 1 1 1
    let h₂ := vandermondeESIP4Node 5 1 1 1 2
    let rhsPoly : (ZMod 2)[X] := (1 + X ^ 1) ^ 2 * (binarySubsetPoly 0 * binarySubsetPoly 1 + X ^ 2)
    (h₀ * h₁ + h₀ * h₂ + h₁ * h₂ ≠
      Ideal.Quotient.mk (Ideal.span ({X ^ 5 + 1} : Set (ZMod 2)[X])) rhsPoly) ∧
    (modBaseRingHom 5 1 (h₀ * h₁ + h₀ * h₂ + h₁ * h₂) ≠ basePolyMk 5 1 rhsPoly) := by
  have hdiff : modBaseRingHom 5 1 (vandermondeESIP4Node 5 1 1 1 0 *
      vandermondeESIP4Node 5 1 1 1 1 +
      vandermondeESIP4Node 5 1 1 1 0 * vandermondeESIP4Node 5 1 1 1 2 +
      vandermondeESIP4Node 5 1 1 1 1 * vandermondeESIP4Node 5 1 1 1 2) ≠
      basePolyMk 5 1 ((1 + X ^ 1) ^ 2 * (binarySubsetPoly 0 * binarySubsetPoly 1 + X ^ 2)) := by
    rw [vandermondeESIP4Node_of_lt _ _ _ _ (by decide),
      vandermondeESIP4Node_of_lt _ _ _ _ (by decide),
      vandermondeESIP4Node_of_ge _ _ _ _ (by decide),
      mul_zero, mul_zero, add_zero, add_zero, ← map_mul, modBaseRingHom_mk]
    have hb0 : binarySubsetPoly 0 = 0 := binarySubsetPoly_zero
    have hb1 : binarySubsetPoly 1 = 1 := by simpa using binarySubsetPoly_two_pow 0
    simp only [Fin.val_zero, Fin.val_one, hb0, hb1]
    intro heq
    have hsub : ((0 + X ^ 1) * (1 + X ^ 1) * ((1 + X ^ 1) * (1 + X ^ 1)) : (ZMod 2)[X]) -
        ((1 + X ^ 1) ^ 2 * (0 * 1 + X ^ 2)) = X ^ 3 + X := by
      have h2 : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
      linear_combination h2 * X ^ 2
    have hmod_zero : basePolyMk 5 1 (X ^ 3 + X) = 0 := by
      rw [← hsub, map_sub, heq, sub_self]
    refine basePolyMk_ne_zero_of_degree_lt (p := 5) (τ := 1) ?_ ?_ hmod_zero
    · intro h0
      have hc := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 1) h0; simp at hc
    · rw [degree_allOneStepPoly (by decide) (by decide)]
      refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
      · rw [degree_X_pow]; exact WithBot.coe_lt_coe.mpr (by decide)
      · rw [degree_X]; exact WithBot.coe_lt_coe.mpr (by decide)
  refine ⟨fun h ↦ hdiff ?_, hdiff⟩
  have hc := congrArg (modBaseRingHom 5 1) h
  change modBaseRingHom 5 1 (vandermondeESIP4Node 5 1 1 1 0 *
      vandermondeESIP4Node 5 1 1 1 1 +
      vandermondeESIP4Node 5 1 1 1 0 * vandermondeESIP4Node 5 1 1 1 2 +
      vandermondeESIP4Node 5 1 1 1 1 * vandermondeESIP4Node 5 1 1 1 2) =
    modBaseRingHom 5 1 (Ideal.Quotient.mk (Ideal.span ({X ^ (5 * 1) + 1} : Set (ZMod 2)[X]))
      ((1 + X ^ 1) ^ 2 * (binarySubsetPoly 0 * binarySubsetPoly 1 + X ^ 2))) at hc
  rwa [modBaseRingHom_mk] at hc

/-! ### Concrete joint non-vacuity witnesses (`p = 5`, `minIrredDeg 5 = 4`) -/

/-- For $p = 5$, $2$ is a primitive root modulo $5$, so `orderOf (2 : ZMod 5) = 4` and
`minIrredDeg 5 = 4` (`main_arxiv.tex:853`). -/
theorem minIrredDeg_five : minIrredDeg 5 = 4 := by
  have hprim : orderOf (2 : ZMod 5) = 4 := by
    rw [orderOf_eq_iff (by decide : 0 < 4)]
    refine ⟨by decide, fun m hm0 hm4 ↦ ?_⟩
    interval_cases m <;> decide
  exact minIrredDeg_eq_sub_one_of_orderOf_two (by norm_num) (by decide) hprim

/-- Joint non-vacuity witness on the intended domain for Constructions 1, 2, `r = 3` V-ESIP, and
Construction 3 at $p = 5, \tau = 2$ (`m = 10`). -/
theorem nonvacuity_constructions_five :
    let a : Fin 2 → TauCeti.BinaryCyclicRing (5 * 2) := fun i ↦
      Ideal.Quotient.mk (Ideal.span ({X ^ (5 * 2) + 1} : Set (ZMod 2)[X]))
        (if i.1 = 0 then 0 else 1)
    let b : Fin 3 → TauCeti.BinaryCyclicRing (5 * 2) := fun j ↦
      Ideal.Quotient.mk (Ideal.span ({X ^ (5 * 2) + 1} : Set (ZMod 2)[X]))
        (if j.1 = 0 then X else if j.1 = 1 then X + 1 else X ^ 2)
    TauCeti.IsMDSArrayCode (vesipCode (5 * 2) 2 2 4 (cauchyESIPMatrix 5 2 2 4 a b)) 3 ∧
    TauCeti.IsMDSArrayCode
      (vetbrCode (5 * 2) 2 3 8 (vandermondeETBRMatrix (5 * 2) 2 3 3)) 5 ∧
    TauCeti.IsMDSArrayCode
      (vesipCode (5 * 2) 2 3 8 (vandermondeETBRMatrix (5 * 2) 2 3 3)) 7 ∧
    TauCeti.IsMDSArrayCode
      (vesipCode (5 * 2) 2 4 3 (vandermondeESIP4Matrix (5 * 2) 2 1 1)) 2 := by
  intro a b
  have hp1 : 1 < 5 := by decide
  have hp_odd : Odd 5 := by decide
  let _ : NeZero (5 * 2) := ⟨by decide⟩
  have hdeg_X1 : (X + 1 : (ZMod 2)[X]).degree < (4 : WithBot ℕ) :=
    lt_of_le_of_lt (degree_add_le _ _) (max_lt
      (by rw [degree_X]; exact WithBot.coe_lt_coe.mpr (by decide))
      (by rw [degree_one]; exact WithBot.coe_lt_coe.mpr (by decide)))
  have hpoly_lt : ∀ (f : (ZMod 2)[X]), f.degree < (4 : WithBot ℕ) →
      f.degree < (minIrredDeg 5 : WithBot ℕ) := fun f hf ↦ by
    rwa [minIrredDeg_five]
  have ha_poly : ∀ i : Fin 2, auxToPoly (5 * 2) (a i) = if i.1 = 0 then 0 else 1 := fun i ↦ by
    refine auxToPoly_mk_of_degree_lt (5 * 2) ?_
    fin_cases i
    · simp only [↓reduceIte, degree_zero]; exact WithBot.bot_lt_coe _
    · simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, degree_one]
      exact WithBot.coe_lt_coe.mpr (by decide)
  have hb_poly : ∀ j : Fin 3, auxToPoly (5 * 2) (b j) =
      if j.1 = 0 then X else if j.1 = 1 then X + 1 else X ^ 2 := fun j ↦ by
    refine auxToPoly_mk_of_degree_lt (5 * 2) ?_
    fin_cases j
    · simp only [↓reduceIte, degree_X]; exact WithBot.coe_lt_coe.mpr (by decide)
    · simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
      exact lt_trans hdeg_X1 (WithBot.coe_lt_coe.mpr (by decide))
    · simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
        ↓reduceIte, degree_X_pow]
      exact WithBot.coe_lt_coe.mpr (by decide)
  have ha_inj : Function.Injective a := fun i₁ i₂ h ↦ by
    have hp := congrArg (auxToPoly (5 * 2)) h
    rw [ha_poly, ha_poly] at hp
    fin_cases i₁ <;> fin_cases i₂ <;> simp only [↓reduceIte,
      show (1 : ℕ) ≠ 0 by decide] at hp ⊢
    · exact False.elim (zero_ne_one hp)
    · exact False.elim (one_ne_zero hp)
  have hb_inj : Function.Injective b := fun j₁ j₂ h ↦ by
    have hp := congrArg (auxToPoly (5 * 2)) h
    rw [hb_poly, hb_poly] at hp
    fin_cases j₁ <;> fin_cases j₂ <;> simp only [↓reduceIte,
      show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
      show (2 : ℕ) ≠ 1 by decide] at hp ⊢
    · have hc0 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 0) hp; simp at hc0
    · have hc1 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 1) hp; simp at hc1
    · have hc0 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 0) hp; simp at hc0
    · have hc0 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 0) hp; simp at hc0
    · have hc1 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 1) hp; simp at hc1
    · have hc0 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 0) hp; simp at hc0
  have ha_deg : ∀ i : Fin 2, (auxToPoly (5 * 2) (a i)).degree < (minIrredDeg 5 : WithBot ℕ) :=
    fun i ↦ hpoly_lt _ (by
      rw [ha_poly]; fin_cases i
      · simp only [↓reduceIte, degree_zero]; exact WithBot.bot_lt_coe _
      · simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, degree_one]
        exact WithBot.coe_lt_coe.mpr (by decide))
  have hb_deg : ∀ j : Fin 3, (auxToPoly (5 * 2) (b j)).degree < (minIrredDeg 5 : WithBot ℕ) :=
    fun j ↦ hpoly_lt _ (by
      rw [hb_poly]; fin_cases j
      · simp only [↓reduceIte, degree_X]; exact WithBot.coe_lt_coe.mpr (by decide)
      · simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; exact hdeg_X1
      · simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
          ↓reduceIte, degree_X_pow]
        exact WithBot.coe_lt_coe.mpr (by decide))
  have hab_ne : ∀ i j, a i ≠ b j := fun i j h ↦ by
    have hp := congrArg (auxToPoly (5 * 2)) h
    rw [ha_poly, hb_poly] at hp
    fin_cases i <;> fin_cases j <;> simp only [↓reduceIte,
      show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
      show (2 : ℕ) ≠ 1 by decide] at hp
    · have hc1 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 1) hp; simp at hc1
    · have hc0 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 0) hp; simp at hc0
    · have hc2 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 2) hp; simp at hc2
    · have hc0 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 0) hp; simp at hc0
    · have hc1 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 1) hp; simp at hc1
    · have hc0 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 0) hp; simp at hc0
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact isMDSArrayCode_vesipCode_cauchy (s := 1) (r := 2) (n := 4) hp1 hp_odd
      (by decide : (2 : ℕ) = 2 ^ 1) (by decide) (by decide) a b ha_inj hb_inj ha_deg hb_deg hab_ne
  · exact isMDSArrayCode_vetbrCode_vandermonde (s := 1) (r := 3) (n₀ := 3) hp1 hp_odd
      (by decide : (2 : ℕ) = 2 ^ 1) (by decide) (by decide) (by rw [minIrredDeg_five]; decide)
  · exact isMDSArrayCode_vesipCode_vandermonde_three (s := 1) (n₀ := 3) hp1 hp_odd
      (by decide : (2 : ℕ) = 2 ^ 1) (by decide) (by rw [minIrredDeg_five]; decide)
  · exact isMDSArrayCode_vesipCode_vandermonde_four (s := 1) (n₁ := 1) (w := 1) hp1 hp_odd
      (by decide : (2 : ℕ) = 2 ^ 1) (by rw [minIrredDeg_five]) (by decide)

/-- Joint non-vacuity witness for the fast syndrome computations and asymptotic XOR complexity
limits of Constructions 2 (`r = 3`, limit `2 = Nat.log 2 3 + 1`) and 3 (`r = 4`, limit `3`). -/
theorem nonvacuity_fastSyndrome_five
    (x₂ : Fin (2 ^ 3) → Fin (10 - 2) → ZMod 2)
    (x₃ : Fin (2 ^ 1 + 1 + 3) → Fin (10 - 2) → ZMod 2) :
    vetbrFastSyndrome 10 2 3 3 x₂ = vetbrSyndrome 10 2 3 3 x₂ ∧
    vesip4FastSyndrome 10 2 1 1 x₃ = vesip4Syndrome 10 2 1 1 x₃ ∧
    Tendsto (fun n₀ : ℕ ↦
        (vetbrTotalXors ((n₀ + 2) * 2) 2 3 n₀ : ℝ) / ((((n₀ + 2) * 2 : ℕ) : ℝ) - 2) /
          (2 ^ n₀ : ℝ)) atTop (𝓝 2) ∧
    Tendsto (fun n₁ : ℕ ↦
        (vesip4TotalXors ((n₁ + 2) * 2) 2 n₁ : ℝ) /
          (((((n₁ + 2) * 2 : ℕ) : ℝ) - 2) * ((2 ^ n₁ : ℝ) + 4))) atTop (𝓝 3) := by
  refine ⟨vetbrFastSyndrome_eq_vetbrSyndrome 10 2 3 3 x₂,
    vesip4FastSyndrome_eq_vesip4Syndrome 10 2 1 1 x₃, ?_, ?_⟩
  · have ht := vetbr_asymptotic_xor_tendsto 3 (τ := 2) (p := fun n ↦ n + 2)
      (m := fun n ↦ (n + 2) * 2) (by decide) (fun _ ↦ by omega) (fun _ ↦ rfl)
      ⟨3, eventually_ge_atTop 1 |>.mono fun n hn ↦ by
        exact_mod_cast (by omega : n + 2 ≤ 3 * n)⟩
    have hlog : (Nat.log 2 3 : ℝ) + 1 = 2 := by norm_num [show Nat.log 2 3 = 1 by decide]
    rw [hlog] at ht
    refine ht.congr fun n ↦ ?_
    rw [← div_div]; rfl
  · exact vesip4_asymptotic_xor_tendsto (τ := 2) (p := fun n ↦ n + 2)
      (m := fun n ↦ (n + 2) * 2) (by decide) (fun _ ↦ by omega) (fun _ ↦ rfl)
      ⟨3, eventually_ge_atTop 1 |>.mono fun n hn ↦ by
        exact_mod_cast (by omega : n + 2 ≤ 3 * n)⟩

end Papers.arxiv_2310_08271
