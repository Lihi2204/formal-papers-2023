module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark E. AlSukaiti, Nafaa Chbili, "Alexander
   and Jones Polynomials of weaving 3-braid links and Whitney rank polynomials of Lucas
   lattice", arXiv:2303.11398, https://arxiv.org/abs/2303.11398v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11398.FoxConjectureFigure1
public import PaperLib.KnotTheory.JonesPolynomial.Basic

/-!
# Source Typographical Notes: Counterexamples and Repaired Statements (`arXiv:2303.11398v1`)

This module records compiling counterexamples on the genuine mathematical objects of
AlSukaiti–Chbili (`arXiv:2303.11398v1`, `Weavingknotsarxiv.tex`)
together with the repaired theorems:

1. **Corollary 3.5 closing prose (`Weavingknotsarxiv.tex`, line 371)**: the closing sentence writes
   $\det(W(3,n)) = L_n - 2$ instead of the displayed formula $\det(W(3,n)) = L_{2n} - 2$
   (line 354). For $n = 2$, $V_{W(3,2)}(-1) = L_4 - 2 = 5 \ne 1 = L_2 - 2$.
2. **Section 4 telescoping expansion (`Weavingknotsarxiv.tex`, lines 543–545)**: the telescoping
   sum for $\alpha_{n,k}$ ($2 < k < n - 1$ on line 543 and $k = n - 1$ on lines 544–545) is written
   with upper summation limit $(k - 1)/2$ and without the parity term $k \bmod 2$, omitting
   $k \bmod 2 = 1$ for odd $k$ (e.g., $n = 5, k = 3$ gives $23 \ne 24$; $n = 4, k = 3$ gives
   $12 \ne 13$) and omitting the $i = k/2$ summand $\alpha_{n - k/2, 1}$ for even $k$ (e.g.,
   $n = 6, k = 4$ gives $53 \ne 58$; $n = 5, k = 4$ gives $25 \ne 29$).
3. **Section 3 generalized Lucas initial condition (`Weavingknotsarxiv.tex`, line 349)**: the
   printed recurrence defines the generalized Lucas numbers $L_{m,k}$ with $L_0 = 2, L_1 = 1,
   L_{m,k} = m L_{m,k-1} + L_{m,k-2}$, which contradicts Corollary 3.5 (line 355) and the Binet
   formula in its proof (line 361, where $L_{m,1} = m$). For $m = 2, n = 1$, $L_1 = 1$ yields
   $L_{2,2} - 2 = 2 \ne 4 = |V_{W(3,1,2)}(-1)|$.
4. **Section 4 opening restatement of Theorem 1.2(1) (`Weavingknotsarxiv.tex`, line 411)**: the
   displayed formula for $\alpha_{n,k}$ writes the sign factor as $(-1)^{k - n + i}$ instead of
   $(-1)^{k - n + i + 1}$, negating $\alpha_{n,k}$ (e.g., at $n = 1, k = 0$, it yields
   $-1 \ne 1 = \alpha_{1,0}$).
5. **Section 2 Jones skein relation (`Weavingknotsarxiv.tex`, line 183)**: the background Jones
   skein relation is printed as $t V_{L_+}(t) - t^{-1} V_{L_-}(t) = (\sqrt{t} + \frac{1}{\sqrt{t}})
   V_{L_0}(t)$, which disagrees with both standard convention
   $t^{-1} V_{L_+}(t) - t V_{L_-}(t) = (\sqrt{t} - \frac{1}{\sqrt{t}}) V_{L_0}(t)$ and Birman's
   formula (line 189). For the two-strand skein triple $(\sigma_1, \sigma_1^{-1}, 1)$, the
   printed relation evaluates unequally (at $t = 1$, $0 \ne -4$).
-/

@[expose] public section

namespace Papers.arxiv_2303_11398

open _root_.TauCeti LaurentPolynomial

/-- **Source note 1 counterexample (`Weavingknotsarxiv.tex`, line 371)**: for the classical weaving
3-braid link $W(3,2)$ ($n = 2$), the Jones determinant $V_{W(3,2)}(-1)$ equals $5$, whereas
$L_2 - 2 = 1$. -/
theorem erratum_corollary35_det_formula_counterexample :
    eval₂ (Int.castRingHom ℚ) (-1 : ℚˣ)
        (halfExponentCompress (weavingLink 2).jonesPolynomial) ≠
      (Nat.lucas 2 : ℚ) - 2 := by
  rw [jonesDeterminant_weavingLink 2]
  have hl4 : Nat.lucas 4 = 7 := by
    norm_num [Nat.lucas_add_two, Nat.lucas_zero, Nat.lucas_one]
  have hl2 : Nat.lucas 2 = 3 := by
    norm_num [Nat.lucas_add_two, Nat.lucas_zero, Nat.lucas_one]
  rw [hl4, hl2]
  norm_num

/-- **Source note 1 repaired statement (`Weavingknotsarxiv.tex`, line 354)**: for every $n \ge 0$,
$V_{W(3,n)}(-1) = L_{2n} - 2$. -/
theorem erratum_corollary35_det_formula_repaired (n : ℕ) :
    eval₂ (Int.castRingHom ℚ) (-1 : ℚˣ)
        (halfExponentCompress (weavingLink n).jonesPolynomial) =
      (Nat.lucas (2 * n) : ℚ) - 2 :=
  jonesDeterminant_weavingLink n

/-- **Source note 2 counterexample (`Weavingknotsarxiv.tex`, lines 543–545)**: for $n = 4, k = 3$
($k = n - 1$, odd) and $n = 5, k = 4$ ($k = n - 1$, even), the printed formula with upper limit
$\lfloor (k - 1)/2 \rfloor$ and without $k \bmod 2$ omits $3 \bmod 2 = 1$ (giving $12 \ne 13$) and
omits the $i = 2$ term $\alpha_{3,1} = 4$ (giving $25 \ne 29$). -/
theorem erratum_section4_telescoping_counterexample :
    weavingAlexanderCoeff 4 3 ≠
        2 + weavingAlexanderCoeff 3 3 +
          ∑ i ∈ Finset.Icc 1 ((3 - 1) / 2), weavingAlexanderCoeff (4 - i) (3 - 2 * i + 1) ∧
      weavingAlexanderCoeff 5 4 ≠
        2 + weavingAlexanderCoeff 4 4 +
          ∑ i ∈ Finset.Icc 1 ((4 - 1) / 2), weavingAlexanderCoeff (5 - i) (4 - 2 * i + 1) := by
  obtain ⟨_, _, r3, r4, r5, _⟩ := weavingAlexanderCoeff_table_n1_to_n10
  have ha31 : weavingAlexanderCoeff 3 1 = 4 := by
    have := congrArg (fun l : List ℤ ↦ l[1]?) r3; simpa using this
  have ha32 : weavingAlexanderCoeff 3 2 = 6 := by
    have := congrArg (fun l : List ℤ ↦ l[2]?) r3; simpa using this
  have ha33 : weavingAlexanderCoeff 3 3 = 4 := by
    have := congrArg (fun l : List ℤ ↦ l[3]?) r3; simpa using this
  have ha43 : weavingAlexanderCoeff 4 3 = 13 := by
    have := congrArg (fun l : List ℤ ↦ l[3]?) r4; simpa using this
  have ha44 : weavingAlexanderCoeff 4 4 = 10 := by
    have := congrArg (fun l : List ℤ ↦ l[4]?) r4; simpa using this
  have ha54 : weavingAlexanderCoeff 5 4 = 29 := by
    have := congrArg (fun l : List ℤ ↦ l[4]?) r5; simpa using this
  constructor
  · have hdiv : (3 - 1) / 2 = 1 := rfl
    rw [hdiv, Finset.Icc_self, Finset.sum_singleton]
    simp only [Nat.reduceSubDiff, Nat.mul_one]
    rw [ha43, ha33, ha32]
    norm_num
  · have hdiv : (4 - 1) / 2 = 1 := rfl
    rw [hdiv, Finset.Icc_self, Finset.sum_singleton]
    simp only [Nat.reduceSubDiff, Nat.mul_one]
    rw [ha54, ha44, ha43]
    norm_num

/-- **Source note 2 strict-range counterexample (`Weavingknotsarxiv.tex`, line 543)**: for
$2 < k < n - 1$, both odd ($n = 5, k = 3$, giving $23 \ne 24$) and even ($n = 6, k = 4$, giving
$53 \ne 58$) fail under the printed formula with upper limit $\lfloor (k - 1)/2 \rfloor$ and
without $k \bmod 2$. -/
theorem erratum_section4_telescoping_strict_counterexample :
    weavingAlexanderCoeff 5 3 ≠
        weavingAlexanderCoeff 4 3 +
          ∑ i ∈ Finset.Icc 1 ((3 - 1) / 2), weavingAlexanderCoeff (5 - i) (3 - 2 * i + 1) ∧
      weavingAlexanderCoeff 6 4 ≠
        weavingAlexanderCoeff 5 4 +
          ∑ i ∈ Finset.Icc 1 ((4 - 1) / 2), weavingAlexanderCoeff (6 - i) (4 - 2 * i + 1) := by
  obtain ⟨_, _, _, r4, r5, r6, _⟩ := weavingAlexanderCoeff_table_n1_to_n10
  have ha42 : weavingAlexanderCoeff 4 2 = 10 := by
    have := congrArg (fun l : List ℤ ↦ l[2]?) r4; simpa using this
  have ha43 : weavingAlexanderCoeff 4 3 = 13 := by
    have := congrArg (fun l : List ℤ ↦ l[3]?) r4; simpa using this
  have ha53 : weavingAlexanderCoeff 5 3 = 24 := by
    have := congrArg (fun l : List ℤ ↦ l[3]?) r5; simpa using this
  have ha54 : weavingAlexanderCoeff 5 4 = 29 := by
    have := congrArg (fun l : List ℤ ↦ l[4]?) r5; simpa using this
  have ha64 : weavingAlexanderCoeff 6 4 = 58 := by
    have := congrArg (fun l : List ℤ ↦ l[4]?) r6; simpa using this
  constructor
  · have hdiv : (3 - 1) / 2 = 1 := rfl
    rw [hdiv, Finset.Icc_self, Finset.sum_singleton]
    simp only [Nat.reduceSubDiff, Nat.mul_one]
    rw [ha53, ha43, ha42]
    norm_num
  · have hdiv : (4 - 1) / 2 = 1 := rfl
    rw [hdiv, Finset.Icc_self, Finset.sum_singleton]
    simp only [Nat.reduceSubDiff, Nat.mul_one]
    rw [ha64, ha54, ha53]
    norm_num

/-- **Source note 2 repaired statement (`Weavingknotsarxiv.tex`, lines 543–545)**: for all $n \ge 3$
and $2 < k \le n - 1$,
$$\alpha_{n,k} = \alpha_{n-1,k} + \sum_{i=1}^{\lfloor k/2 \rfloor} \alpha_{n-i, k - 2i + 1}
  + (k \bmod 2) + (\text{if } k = n - 1 \text{ then } 2 \text{ else } 0).$$ -/
theorem erratum_section4_telescoping_repaired {n k : ℕ} (hn : 3 ≤ n) (hk2 : 2 < k)
    (hkn : k ≤ n - 1) :
    weavingAlexanderCoeff n k =
      weavingAlexanderCoeff (n - 1) k +
        (∑ i ∈ Finset.Icc 1 (k / 2), weavingAlexanderCoeff (n - i) (k - 2 * i + 1)) +
        (k % 2 : ℤ) + (if k = n - 1 then 2 else 0) :=
  weavingAlexanderCoeff_telescoping hn hk2 hkn

/-- **Source note 3 counterexample (`Weavingknotsarxiv.tex`, line 349)**: the printed generalized
Lucas recurrence with $L_0 = 2, L_1 = 1, L_{m,k} = m L_{m,k-1} + L_{m,k-2}$ contradicts
Corollary 3.5 (and line 361's Binet formula, which has $L_{m,1} = m$) at $m = 2, n = 1$, since
$L_{2,2} - 2 = 2 \ne 4 = |V_{W(3,1,2)}(-1)|$. -/
theorem erratum_section3_generalizedLucas_init_counterexample :
    ∀ L : ℕ → ℤ, L 0 = 2 → L 1 = 1 →
      (∀ k, L (k + 2) = 2 * L (k + 1) + L k) →
      |eval₂ (Int.castRingHom ℚ) (-1 : ℚˣ)
          (halfExponentCompress (generalizedWeavingLink 1 2).jonesPolynomial)| ≠
        (L (2 * 1) : ℚ) - 2 := by
  intro L h0 h1 hrec
  rw [abs_jonesDeterminant_generalizedWeavingLink 1 2]
  have hL2 : L (2 * 1) = 4 := by
    have h := hrec 0
    rw [h0, h1] at h
    simpa using h
  have hV2 : LinearRecurrence.lucasV (((2 : ℕ) : ℤ) : ℚ) (-1) (2 * 1) = 6 := by
    rw [show 2 * 1 = 0 + 2 by rfl, LinearRecurrence.lucasV_add_two]
    simp only [zero_add, LinearRecurrence.lucasV_one, LinearRecurrence.lucasV_zero]
    norm_num
  rw [hL2, hV2]
  norm_num

/-- **Source note 3 repaired statement (`Weavingknotsarxiv.tex`, lines 355 & 361)**: with the
standard generalized Lucas initial values $L_{m,0} = 2, L_{m,1} = m$ (`LinearRecurrence.lucasV`),
$|V_{W(3,n,m)}(-1)| = L_{m,2n} - 2$ for all $n, m \ge 0$. -/
theorem erratum_section3_generalizedLucas_init_repaired (n m : ℕ) :
    |eval₂ (Int.castRingHom ℚ) (-1 : ℚˣ)
        (halfExponentCompress (generalizedWeavingLink n m).jonesPolynomial)| =
      (LinearRecurrence.lucasV (m : ℤ) (-1) (2 * n) : ℚ) - 2 :=
  abs_jonesDeterminant_generalizedWeavingLink n m

/-- **Source note 4 counterexample (`Weavingknotsarxiv.tex`, line 411)**: the Section 4 opening
restatement of Theorem 1.2(1) omits $+ 1$ in the exponent $(-1)^{k - n + i}$, negating
$\alpha_{n,k}$; at $n = 1, k = 0$, it yields $-1 \ne 1 = \alpha_{1,0}$. -/
theorem erratum_section4_alpha_sign_counterexample :
    (weavingAlexanderCoeff 1 0 : ℚ) ≠
      ∑ i ∈ Finset.range 1,
        (-1 : ℚ) ^ ((0 : ℤ) - (1 : ℤ) + (i : ℤ)) *
          ((2 * (1 : ℚ) * (Nat.factorial (1 + i) : ℚ)) /
            ((Nat.factorial (1 - i - 1) : ℚ) * (Nat.factorial (2 * i + 2) : ℚ))) *
          (if (0 + i + 1 : ℤ) < 1 then 0 else (trinomialCoeff i (0 + i + 1 - 1) : ℚ)) := by
  obtain ⟨r1, _⟩ := weavingAlexanderCoeff_table_n1_to_n10
  have ha10 : weavingAlexanderCoeff 1 0 = 1 := by
    have := congrArg (fun l : List ℤ ↦ l[0]?) r1
    simpa using this
  have ht00 : trinomialCoeff 0 (0 + 0 + 1 - 1) = 1 := trinomialCoeff_zero_right 0
  rw [ha10, Finset.sum_range_one, ht00]
  norm_num

/-- **Source note 4 repaired statement (`Weavingknotsarxiv.tex`, line 411)**: with the corrected
sign factor $(-1)^{k - n + i + 1}$, the rational factorial-trinomial formula matches
`weavingAlexanderCoeff n k` for all $n, k \ge 0$. -/
theorem erratum_section4_alpha_sign_repaired (n k : ℕ) :
    (weavingAlexanderCoeff n k : ℚ) =
      ∑ i ∈ Finset.range n,
        (-1 : ℚ) ^ ((k : ℤ) - (n : ℤ) + (i : ℤ) + 1) *
          ((2 * (n : ℚ) * (Nat.factorial (n + i) : ℚ)) /
            ((Nat.factorial (n - i - 1) : ℚ) * (Nat.factorial (2 * i + 2) : ℚ))) *
          (if (k + i + 1 : ℤ) < n then 0 else (trinomialCoeff i (k + i + 1 - n) : ℚ)) :=
  weavingAlexanderCoeff_eq_rat n k

/-- **Source note 5 counterexample (`Weavingknotsarxiv.tex`, line 183)**: for the two-strand
skein triple $b_+ = \sigma_1$, $b_- = \sigma_1^{-1}$, $b_0 = 1 \in B_2$, the printed Jones skein
relation $t V_{L_+}(t) - t^{-1} V_{L_-}(t) = (\sqrt{t} + \frac{1}{\sqrt{t}}) V_{L_0}(t)$
evaluates unequally (at $t = 1$, $0 \ne -4$). -/
theorem erratum_section2_jones_skein_counterexample :
    (LaurentPolynomial.T (2 : ℤ) : ℤ[T;T⁻¹]) *
        (⟨1, BraidGroup.sigma (n := 2) 0⟩ : TauCeti.MarkovBraid).jonesPolynomial -
      (LaurentPolynomial.T (-2 : ℤ) : ℤ[T;T⁻¹]) *
        (⟨1, (BraidGroup.sigma (n := 2) 0)⁻¹⟩ : TauCeti.MarkovBraid).jonesPolynomial ≠
      (LaurentPolynomial.T (1 : ℤ) + LaurentPolynomial.T (-1 : ℤ)) *
        (⟨1, (1 : BraidGroup 2)⟩ : TauCeti.MarkovBraid).jonesPolynomial := by
  have hpos : (⟨1, BraidGroup.sigma (n := 2) 0⟩ : TauCeti.MarkovBraid).jonesPolynomial = 1 :=
    TauCeti.MarkovBraid.jonesPolynomial_sigma
  have hneg :
      (⟨1, (BraidGroup.sigma (n := 2) 0)⁻¹⟩ : TauCeti.MarkovBraid).jonesPolynomial = 1 := by
    rw [← BraidGroup.mirror_sigma, ← TauCeti.MarkovBraid.mirror_mk,
      TauCeti.MarkovBraid.jonesPolynomial_mirror, hpos, map_one]
  have hone : (⟨1, (1 : BraidGroup 2)⟩ : TauCeti.MarkovBraid).jonesPolynomial =
      -(T 1 + T (-1)) := by
    rw [TauCeti.MarkovBraid.jonesPolynomial_one, pow_one]
  rw [hpos, hneg, hone]
  intro h
  have hc := congrArg (fun p : ℤ[T;T⁻¹] ↦ eval₂ (RingHom.id ℤ) (1 : ℤˣ) p) h
  simp only [map_sub, map_add, map_mul, map_neg, eval₂_T, one_zpow, map_one] at hc
  norm_num at hc

/-- **Source note 5 repaired statement (`Weavingknotsarxiv.tex`, line 183)**: with the standard
convention $t^{-1} V_{L_+}(t) - t V_{L_-}(t) = (\sqrt{t} - \frac{1}{\sqrt{t}}) V_{L_0}(t)$
(matching Birman's formula on line 189), the closed-braid Jones polynomial satisfies
$T^{-2} V(n, b \sigma_i c) - T^2 V(n, b \sigma_i^{-1} c) = (T - T^{-1}) V(n, b c)$
with $T = \sqrt{t}$. -/
theorem erratum_section2_jones_skein_repaired {n : ℕ} (b c : BraidGroup (n + 1)) (i : Fin n) :
    (LaurentPolynomial.T (-2 : ℤ) : ℤ[T;T⁻¹]) *
        (⟨n, b * BraidGroup.sigma (n := n + 1) i * c⟩ :
          TauCeti.MarkovBraid).jonesPolynomial -
      (LaurentPolynomial.T (2 : ℤ) : ℤ[T;T⁻¹]) *
        (⟨n, b * (BraidGroup.sigma (n := n + 1) i)⁻¹ * c⟩ :
          TauCeti.MarkovBraid).jonesPolynomial =
      (LaurentPolynomial.T (1 : ℤ) - LaurentPolynomial.T (-1 : ℤ)) *
        (⟨n, b * c⟩ : TauCeti.MarkovBraid).jonesPolynomial :=
  TauCeti.MarkovBraid.jonesPolynomial_skein b c i

end Papers.arxiv_2303_11398
