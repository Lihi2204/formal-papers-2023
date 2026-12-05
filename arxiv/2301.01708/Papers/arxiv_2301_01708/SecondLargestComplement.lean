module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iswar Mahato, M. Rajesh Kannan, "Extremal
   problems for the eccentricity matrices of complements of trees", arXiv:2301.01708 (v1),
   https://arxiv.org/abs/2301.01708. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01708.AdjacencySecondEigenvalue
public import Papers.arxiv_2301_01708.TreeEccentricitySecondEigenvalue

import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

/-!
# Extremal Second Largest $\mathcal{E}$-Eigenvalue of Tree Complements

This module formalizes all results of Section 4 of Iswar Mahato and M. Rajesh Kannan,
*Extremal problems for the eccentricity matrices of complements of trees* (`arXiv:2301.01708v1`),
under standard Lean axioms:

1. **Diameter-$3$ ordering**: strict increasing monotonicity of $\xi_2((T_{n,3}^{a,b})^c)$ along
   $0 \le a \le \lfloor (n - 4) / 2 \rfloor$ with $a + b = n - 4$, together with closed-form
   evaluations at $a = 0$ and $a = \lfloor (n - 4) / 2 \rfloor$.
2. **Diameter-$3$ minimum and maximum corollaries**: sharp lower bound ($T \cong T_{n,3}^{0,n-4}$)
   and parity-split sharp upper bound
   ($T \cong T_{n,3}^{\lfloor (n-4)/2 \rfloor, \lceil (n-4)/2 \rceil}$) for $\xi_2(T^c)$ among
   trees of diameter $3$.
3. **Global minimum of $\xi_2(T^c)$ in $\mathcal{T}_n^c$**: among all trees on $n \ge 4$ vertices
   with connected complement ($\mathrm{diam}(T) \ge 3$), $(T_{n,3}^{0,n-4})^c$ uniquely minimizes
   $\xi_2(T^c)$.
4. **Global maximum of $\xi_2(T^c)$ in $\mathcal{T}_n^c$**: for $T \ncong D_{n,5}^{s-1,s-1}$,
   $\xi_2(T^c) \le \sqrt{2(n - 3)}$ with equality iff $n = 2s + 3$ and
   $T \cong D_{n,4}^{s-1,s-1}, D_{n,5}^{s-2,s-1}, D_{n,6}^{s-2,s-2}$; for
   $T \cong D_{2s+4,5}^{s-1,s-1}$, $\xi_2(T^c) = 2x > \sqrt{2(n - 3)}$ where $x$ is the unique
   positive root of $x^3 + x^2 - (s + 1)x - s = 0$.
5. **Nordhaus–Gaddum lower bound for $\xi_2(T) + \xi_2(T^c)$**: sharp lower bound across all trees
   on $n \ge 4$ vertices with connected complement, attained uniquely by $T_{n,3}^{0,n-4}$.

## Main declarations

- **Diameter-$3$ ordering & evaluations**: `eccSecondEigenvalue_compl_treeT3_strictMono`,
  `eccSecondEigenvalue_compl_treeT3_zero_eq`, `eccSecondEigenvalue_compl_treeT3_balanced_eq`.
- **Diameter-$3$ extremal corollaries**: `eccSecondEigenvalue_compl_ge_of_diam_eq_three`,
  `eccSecondEigenvalue_compl_eq_min_diam_three_iff`,
  `eccSecondEigenvalue_compl_le_of_diam_eq_three`,
  `eccSecondEigenvalue_compl_eq_max_diam_three_iff`.
- **Global minimum in $\mathcal{T}_n^c$**: `eccSecondEigenvalue_compl_treeT3_zero_lt_two`,
  `eccSecondEigenvalue_compl_ge_treeT3_zero`, `eccSecondEigenvalue_compl_eq_treeT3_zero_iff`.
- **Global maximum in $\mathcal{T}_n^c$**: `eccSecondEigenvalue_compl_le_sqrt_two_mul`,
  `eccSecondEigenvalue_compl_eq_sqrt_two_mul_iff`,
  `eccSecondEigenvalue_compl_endStarTree_five_eq_two_mul_hofmeisterRoot`,
  `eccSecondEigenvalue_compl_eq_two_mul_hofmeisterRoot_of_iso`.
- **Nordhaus–Gaddum bound**: `eccSecondEigenvalue_add_compl_ge`,
  `eccSecondEigenvalue_add_compl_eq_iff`.
- **Errata counterexamples & active witnesses**: `counterexample_cor_4_1_printed_factor`,
  `counterexample_thm_4_3_uncomplemented`, `counterexample_thm_4_3_misprinted_cubic`,
  `eccSecondEigenvalue_add_compl_treeT3_zero_one_witness`,
  `endStarTree_four_zero_zero_compl_max_witness`,
  `treeT3_one_one_compl_diam_three_max_witness`.

## Source correspondence

- Section 4, Theorem 4.1 (`\label{comple-sec-ordering}`, `24-12-22.tex`, lines 364–377):
  `eccSecondEigenvalue_compl_treeT3_strictMono`, `eccSecondEigenvalue_compl_treeT3_zero_eq`,
  `eccSecondEigenvalue_compl_treeT3_balanced_eq`.
- Section 4, Corollary 4.1 (`\label{min-second-diam3}`, `24-12-22.tex`, lines 381–388):
  `eccSecondEigenvalue_compl_ge_of_diam_eq_three`,
  `eccSecondEigenvalue_compl_eq_min_diam_three_iff`.
- Section 4, Corollary 4.2 (`\label{max-second-diam3}`, `24-12-22.tex`, lines 390–410):
  `eccSecondEigenvalue_compl_le_of_diam_eq_three`,
  `eccSecondEigenvalue_compl_eq_max_diam_three_iff`.
- Section 4, Theorem 4.2 (`\label{comple-sec-larg-min}`, `24-12-22.tex`, lines 414–423):
  `eccSecondEigenvalue_compl_ge_treeT3_zero`, `eccSecondEigenvalue_compl_eq_treeT3_zero_iff`.
- Section 4, Theorem 4.3 (`\label{comple-sec-larg-max}`, `24-12-22.tex`, lines 427–445):
  `eccSecondEigenvalue_compl_le_sqrt_two_mul`, `eccSecondEigenvalue_compl_eq_sqrt_two_mul_iff`,
  `eccSecondEigenvalue_compl_endStarTree_five_eq_two_mul_hofmeisterRoot`,
  `eccSecondEigenvalue_compl_eq_two_mul_hofmeisterRoot_of_iso`.
- Section 4, Theorem 4.4 (`24-12-22.tex`, lines 449–453):
  `eccSecondEigenvalue_add_compl_ge`, `eccSecondEigenvalue_add_compl_eq_iff`.
-/

public section

open SimpleGraph Polynomial
open scoped Finset Matrix

namespace Papers.arxiv_2301_01708

private def complIsoOfIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    Gᶜ ≃g Hᶜ where
  toEquiv := φ.toEquiv
  map_rel_iff' := by simp [compl_adj, φ.map_adj_iff, φ.injective.eq_iff]

private lemma four_le_card_of_diam_eq_three {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hd : T.diam = 3) : 4 ≤ Fintype.card V := by
  obtain ⟨a, b, -, -, ⟨φ⟩⟩ := (diam_eq_three_iff_exists_iso_treeT3 hT).mp hd
  have hc := Fintype.card_congr φ.toEquiv
  rw [card_endStarVertex] at hc
  omega

/-! ### 1. Diameter-$3$ Ordering and Extremal Corollaries for $\xi_2(T^c)$ -/

section DiamThreeSecondEigenvalue

/-- **Strict increasing ordering of $\xi_2((T_{n,3}^{a,b})^c)$ along
$0 \le a \le \lfloor (n - 4) / 2 \rfloor$**: if `a₁ + b₁ = n - 4`, `a₂ + b₂ = n - 4`, `a₂ ≤ b₂`,
and `a₁ < a₂`, then `eccSecondEigenvalue (treeT3 a₁ b₁)ᶜ < eccSecondEigenvalue (treeT3 a₂ b₂)ᶜ`. -/
theorem eccSecondEigenvalue_compl_treeT3_strictMono {n a₁ b₁ a₂ b₂ : ℕ}
    (hab₁ : a₁ + b₁ = n - 4) (hab₂ : a₂ + b₂ = n - 4)
    (hle₂ : a₂ ≤ b₂) (hlt : a₁ < a₂) :
    eccSecondEigenvalue (treeT3 a₁ b₁)ᶜ < eccSecondEigenvalue (treeT3 a₂ b₂)ᶜ := by
  rw [treeT3_def, eccSecondEigenvalue_compl_endStarTree_three,
    eccSecondEigenvalue_compl_endStarTree_three, treeT3PosRoot2_def, treeT3PosRoot2_def]
  have hsum : (a₂ + b₂ + 4 : ℝ) = (a₁ + b₁ + 4 : ℝ) := by
    exact_mod_cast congrArg (· + 4) (hab₂.trans hab₁.symm)
  have hprod : (a₁ + 1 : ℝ) * (b₁ + 1 : ℝ) < (a₂ + 1 : ℝ) * (b₂ + 1 : ℝ) := by
    have hsum_nat : a₁ + b₁ = a₂ + b₂ := hab₁.trans hab₂.symm
    exact_mod_cast (by nlinarith : (a₁ + 1) * (b₁ + 1) < (a₂ + 1) * (b₂ + 1))
  have hdisc_pos :
      0 ≤ (4 * (a₂ + b₂ + 4 : ℝ) + 1) ^ 2 - 64 * (a₂ + 1 : ℝ) * (b₂ + 1 : ℝ) := by
    have ha : (0 : ℝ) ≤ a₂ := Nat.cast_nonneg a₂
    have hb : (0 : ℝ) ≤ b₂ := Nat.cast_nonneg b₂
    have hid :
        (4 * (a₂ + b₂ + 4 : ℝ) + 1) ^ 2 - 64 * (a₂ + 1 : ℝ) * (b₂ + 1 : ℝ) =
          16 * ((a₂ : ℝ) - (b₂ : ℝ)) ^ 2 + 72 * ((a₂ : ℝ) + (b₂ : ℝ)) + 225 := by ring
    rw [hid]; nlinarith [sq_nonneg ((a₂ : ℝ) - (b₂ : ℝ))]
  have hsqrt_lt :
      Real.sqrt ((4 * (a₂ + b₂ + 4 : ℝ) + 1) ^ 2 - 64 * (a₂ + 1 : ℝ) * (b₂ + 1 : ℝ)) <
        Real.sqrt ((4 * (a₁ + b₁ + 4 : ℝ) + 1) ^ 2 - 64 * (a₁ + 1 : ℝ) * (b₁ + 1 : ℝ)) := by
    refine Real.sqrt_lt_sqrt hdisc_pos ?_
    rw [hsum]; linarith
  have hsqrt_le_lin :
      Real.sqrt ((4 * (a₁ + b₁ + 4 : ℝ) + 1) ^ 2 - 64 * (a₁ + 1 : ℝ) * (b₁ + 1 : ℝ)) ≤
        4 * (a₁ + b₁ + 4 : ℝ) + 1 := by
    have ha : (0 : ℝ) ≤ a₁ := Nat.cast_nonneg a₁
    have hb : (0 : ℝ) ≤ b₁ := Nat.cast_nonneg b₁
    exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  exact Real.sqrt_lt_sqrt (by linarith) (by linarith)

/-- Explicit closed form for `eccSecondEigenvalue (treeT3 0 (n - 4))ᶜ` when `4 ≤ n`. -/
theorem eccSecondEigenvalue_compl_treeT3_zero_eq {n : ℕ} (hn : 4 ≤ n) :
    eccSecondEigenvalue (treeT3 0 (n - 4))ᶜ =
      Real.sqrt
        (((4 * (n : ℝ) + 1) - Real.sqrt ((4 * (n : ℝ) + 1) ^ 2 - 64 * ((n : ℝ) - 3))) / 2) := by
  rw [treeT3_def, eccSecondEigenvalue_compl_endStarTree_three, treeT3PosRoot2_def]
  have hnb : ((n - 4 : ℕ) : ℝ) = (n : ℝ) - 4 := Nat.cast_sub hn
  simp only [Nat.cast_zero, zero_add, hnb]
  congr 1; congr 1
  · ring_nf

/-- Explicit parity closed form for
`eccSecondEigenvalue (treeT3 ((n - 4) / 2) ((n - 3) / 2))ᶜ` when `4 ≤ n`
(note `(n - 3) / 2 = ⌈(n - 4) / 2⌉` for all `n ≥ 4`). -/
theorem eccSecondEigenvalue_compl_treeT3_balanced_eq {n : ℕ} (hn : 4 ≤ n) :
    eccSecondEigenvalue (treeT3 ((n - 4) / 2) ((n - 3) / 2))ᶜ =
      if Even n then
        Real.sqrt (((4 * (n : ℝ) + 1) - Real.sqrt (72 * (n : ℝ) - 63)) / 2)
      else
        Real.sqrt (((4 * (n : ℝ) + 1) - Real.sqrt (72 * (n : ℝ) - 47)) / 2) := by
  rw [treeT3_def, eccSecondEigenvalue_compl_endStarTree_three, treeT3PosRoot2_def]
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · simp only [show Even n from ⟨k, hk⟩, ↓reduceIte]
    have hk2 : 2 ≤ k := by omega
    have hnk : (n : ℝ) = 2 * (k : ℝ) := by exact_mod_cast (by omega : n = 2 * k)
    have hak : (((n - 4) / 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
      rw [show (n - 4) / 2 = k - 2 by omega, Nat.cast_sub hk2]; norm_num
    have hbk : (((n - 3) / 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
      rw [show (n - 3) / 2 = k - 2 by omega, Nat.cast_sub hk2]; norm_num
    rw [hak, hbk, hnk]; congr 1; congr 1; · ring_nf
  · simp only [Nat.not_even_iff_odd.mpr ⟨k, hk⟩, ↓reduceIte]
    have hk2 : 2 ≤ k := by omega
    have hnk : (n : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
    have hak : (((n - 4) / 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
      rw [show (n - 4) / 2 = k - 2 by omega, Nat.cast_sub hk2]; norm_num
    have hbk : (((n - 3) / 2 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [show (n - 3) / 2 = k - 1 by omega, Nat.cast_sub (by omega : 1 ≤ k)]; norm_num
    rw [hak, hbk, hnk]; congr 1; congr 1; · ring_nf

/-- **Minimum second largest $\mathcal{E}$-eigenvalue among complements of diameter-$3$ trees**:
for any finite tree `T` with `T.diam = 3` and `n = Fintype.card V`,
`√((4n + 1 - √((4n + 1)^2 - 64(n - 3))) / 2) ≤ eccSecondEigenvalue Tᶜ`. -/
theorem eccSecondEigenvalue_compl_ge_of_diam_eq_three {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {T : SimpleGraph V} (hT : T.IsTree) (hd : T.diam = 3) :
    Real.sqrt
        (((4 * (Fintype.card V : ℝ) + 1) -
            Real.sqrt ((4 * (Fintype.card V : ℝ) + 1) ^ 2 -
              64 * ((Fintype.card V : ℝ) - 3))) / 2) ≤
      eccSecondEigenvalue Tᶜ := by
  have hV := four_le_card_of_diam_eq_three hT hd
  rw [← eccSecondEigenvalue_compl_treeT3_zero_eq hV]
  obtain ⟨a, b, hle_ab, hab, ⟨φ⟩⟩ := (diam_eq_three_iff_exists_iso_treeT3 hT).mp hd
  rw [eccSecondEigenvalue_iso (complIsoOfIso φ)]
  rcases eq_or_ne a 0 with rfl | ha_ne
  · have hb : b = Fintype.card V - 4 := by omega
    subst hb; exact le_rfl
  · exact (eccSecondEigenvalue_compl_treeT3_strictMono (n := Fintype.card V)
      (by omega) (by omega) hle_ab (by omega)).le

/-- Equality characterization for `eccSecondEigenvalue_compl_ge_of_diam_eq_three`: equality holds
if and only if `Nonempty (T ≃g treeT3 0 (Fintype.card V - 4))`. -/
theorem eccSecondEigenvalue_compl_eq_min_diam_three_iff {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {T : SimpleGraph V} (hT : T.IsTree) (hd : T.diam = 3) :
    eccSecondEigenvalue Tᶜ =
        Real.sqrt
          (((4 * (Fintype.card V : ℝ) + 1) -
              Real.sqrt ((4 * (Fintype.card V : ℝ) + 1) ^ 2 -
                64 * ((Fintype.card V : ℝ) - 3))) / 2) ↔
      Nonempty (T ≃g treeT3 0 (Fintype.card V - 4)) := by
  have hV := four_le_card_of_diam_eq_three hT hd
  rw [← eccSecondEigenvalue_compl_treeT3_zero_eq hV]
  refine ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ eccSecondEigenvalue_iso (complIsoOfIso φ)⟩
  obtain ⟨a, b, hle_ab, hab, ⟨φ⟩⟩ := (diam_eq_three_iff_exists_iso_treeT3 hT).mp hd
  rw [eccSecondEigenvalue_iso (complIsoOfIso φ)] at heq
  rcases eq_or_ne a 0 with rfl | ha_ne
  · have hb : b = Fintype.card V - 4 := by omega
    subst hb; exact ⟨φ⟩
  · exfalso
    linarith [eccSecondEigenvalue_compl_treeT3_strictMono (n := Fintype.card V)
      (a₁ := 0) (b₁ := Fintype.card V - 4) (a₂ := a) (b₂ := b)
      (by omega) (by omega) hle_ab (by omega)]

/-- **Errata counterexample for the misprinted prefactor**: on `treeT3 0 0` (`n = 4`, isomorphic to
$P_4$, with diameter $3$ and connected complement), `eccSecondEigenvalue (treeT3 0 0)ᶜ = 1`,
whereas the formula `2 * √(4n + 1 - √((4n + 1)^2 - 64(n - 3)))` evaluates to `2 * √2 > 1`. -/
theorem counterexample_cor_4_1_printed_factor :
    (treeT3 0 0).IsTree ∧
      (treeT3 0 0).diam = 3 ∧
      (treeT3 0 0)ᶜ.Connected ∧
      Fintype.card (EndStarVertex 3 0 0) = 4 ∧
      eccSecondEigenvalue (treeT3 0 0)ᶜ = 1 ∧
      2 * Real.sqrt
          (4 * (Fintype.card (EndStarVertex 3 0 0) : ℝ) + 1 -
            Real.sqrt
              ((4 * (Fintype.card (EndStarVertex 3 0 0) : ℝ) + 1) ^ 2 -
                64 * ((Fintype.card (EndStarVertex 3 0 0) : ℝ) - 3))) =
        2 * Real.sqrt 2 ∧
      eccSecondEigenvalue (treeT3 0 0)ᶜ <
        2 * Real.sqrt
          (4 * (Fintype.card (EndStarVertex 3 0 0) : ℝ) + 1 -
            Real.sqrt
              ((4 * (Fintype.card (EndStarVertex 3 0 0) : ℝ) + 1) ^ 2 -
                64 * ((Fintype.card (EndStarVertex 3 0 0) : ℝ) - 3))) := by
  have hcard : Fintype.card (EndStarVertex 3 0 0) = 4 := by rw [card_endStarVertex]
  have hsq : Real.sqrt ((4 * ((4 : ℕ) : ℝ) + 1) ^ 2 - 64 * (((4 : ℕ) : ℝ) - 3)) = 15 := by
    rw [show (4 * ((4 : ℕ) : ℝ) + 1) ^ 2 - 64 * (((4 : ℕ) : ℝ) - 3) = 15 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have heig : eccSecondEigenvalue (treeT3 0 0)ᶜ = 1 := by
    have h := eccSecondEigenvalue_compl_treeT3_zero_eq (n := 4) (by decide)
    rw [hsq] at h; norm_num at h; exact h
  have hrhs :
      2 * Real.sqrt
          (4 * (Fintype.card (EndStarVertex 3 0 0) : ℝ) + 1 -
            Real.sqrt
              ((4 * (Fintype.card (EndStarVertex 3 0 0) : ℝ) + 1) ^ 2 -
                64 * ((Fintype.card (EndStarVertex 3 0 0) : ℝ) - 3))) =
        2 * Real.sqrt 2 := by
    rw [hcard, hsq]; norm_num
  have hlt : (1 : ℝ) < 2 * Real.sqrt 2 := by
    linarith [(Real.lt_sqrt (by norm_num)).mpr (by norm_num : (1 : ℝ) ^ 2 < 2)]
  exact ⟨isTree_endStarTree 3 0 0, diam_endStarTree (by decide) 0 0,
    connected_compl_endStarTree (by decide) 0 0, hcard, heig, hrhs, by rw [heig, hrhs]; exact hlt⟩

/-- **Maximum second largest $\mathcal{E}$-eigenvalue among complements of diameter-$3$ trees**:
for any finite tree `T` with `T.diam = 3` and `n = Fintype.card V`,
`eccSecondEigenvalue Tᶜ ≤ √((4n + 1 - √(72n - 63)) / 2)` if `n` is even, and
`eccSecondEigenvalue Tᶜ ≤ √((4n + 1 - √(72n - 47)) / 2)` if `n` is odd. -/
theorem eccSecondEigenvalue_compl_le_of_diam_eq_three {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {T : SimpleGraph V} (hT : T.IsTree) (hd : T.diam = 3) :
    eccSecondEigenvalue Tᶜ ≤
      if Even (Fintype.card V) then
        Real.sqrt
          (((4 * (Fintype.card V : ℝ) + 1) - Real.sqrt (72 * (Fintype.card V : ℝ) - 63)) / 2)
      else
        Real.sqrt
          (((4 * (Fintype.card V : ℝ) + 1) - Real.sqrt (72 * (Fintype.card V : ℝ) - 47)) / 2) := by
  have hV := four_le_card_of_diam_eq_three hT hd
  rw [← eccSecondEigenvalue_compl_treeT3_balanced_eq hV]
  obtain ⟨a, b, hle_ab, hab, ⟨φ⟩⟩ := (diam_eq_three_iff_exists_iso_treeT3 hT).mp hd
  rw [eccSecondEigenvalue_iso (complIsoOfIso φ)]
  rcases eq_or_lt_of_le (by omega : a ≤ (Fintype.card V - 4) / 2) with rfl | hlt
  · have hb : b = (Fintype.card V - 3) / 2 := by omega
    subst hb; exact le_rfl
  · exact (eccSecondEigenvalue_compl_treeT3_strictMono (n := Fintype.card V)
      (by omega) (by omega) (by omega) hlt).le

/-- Equality characterization for `eccSecondEigenvalue_compl_le_of_diam_eq_three`: equality holds
if and only if `Nonempty (T ≃g treeT3 ((Fintype.card V - 4) / 2) ((Fintype.card V - 3) / 2))`. -/
theorem eccSecondEigenvalue_compl_eq_max_diam_three_iff {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {T : SimpleGraph V} (hT : T.IsTree) (hd : T.diam = 3) :
    eccSecondEigenvalue Tᶜ =
        (if Even (Fintype.card V) then
          Real.sqrt
            (((4 * (Fintype.card V : ℝ) + 1) - Real.sqrt (72 * (Fintype.card V : ℝ) - 63)) / 2)
        else
          Real.sqrt
            (((4 * (Fintype.card V : ℝ) + 1) -
              Real.sqrt (72 * (Fintype.card V : ℝ) - 47)) / 2)) ↔
      Nonempty (T ≃g treeT3 ((Fintype.card V - 4) / 2) ((Fintype.card V - 3) / 2)) := by
  have hV := four_le_card_of_diam_eq_three hT hd
  rw [← eccSecondEigenvalue_compl_treeT3_balanced_eq hV]
  refine ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ eccSecondEigenvalue_iso (complIsoOfIso φ)⟩
  obtain ⟨a, b, hle_ab, hab, ⟨φ⟩⟩ := (diam_eq_three_iff_exists_iso_treeT3 hT).mp hd
  rw [eccSecondEigenvalue_iso (complIsoOfIso φ)] at heq
  rcases eq_or_lt_of_le (by omega : a ≤ (Fintype.card V - 4) / 2) with rfl | hlt
  · have hb : b = (Fintype.card V - 3) / 2 := by omega
    subst hb; exact ⟨φ⟩
  · exfalso
    linarith [eccSecondEigenvalue_compl_treeT3_strictMono (n := Fintype.card V)
      (a₁ := a) (b₁ := b) (a₂ := (Fintype.card V - 4) / 2) (b₂ := (Fintype.card V - 3) / 2)
      (by omega) (by omega) (by omega) hlt]

end DiamThreeSecondEigenvalue

/-! ### 2. Global Minimum of $\xi_2(T^c)$ in $\mathcal{T}_n^c$ -/

section GlobalMinSecondEigenvalue

/-- For every `4 ≤ n`, `eccSecondEigenvalue (treeT3 0 (n - 4))ᶜ < 2`. -/
theorem eccSecondEigenvalue_compl_treeT3_zero_lt_two {n : ℕ} (hn : 4 ≤ n) :
    eccSecondEigenvalue (treeT3 0 (n - 4))ᶜ < 2 := by
  rw [eccSecondEigenvalue_compl_treeT3_zero_eq hn]
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hgt :
      4 * (n : ℝ) - 7 < Real.sqrt ((4 * (n : ℝ) + 1) ^ 2 - 64 * ((n : ℝ) - 3)) := by
    refine (Real.lt_sqrt (by linarith)).mpr ?_
    have hid :
        (4 * (n : ℝ) + 1) ^ 2 - 64 * ((n : ℝ) - 3) = (4 * (n : ℝ) - 7) ^ 2 + 144 := by ring
    linarith
  refine (Real.sqrt_lt' zero_lt_two).mpr ?_
  norm_num
  linarith

/-- **Global minimum of $\xi_2(T^c)$ in $\mathcal{T}_n^c$**: for every finite tree `T` on
`4 ≤ Fintype.card V` vertices with connected complement (`3 ≤ T.diam`),
`eccSecondEigenvalue (treeT3 0 (Fintype.card V - 4))ᶜ ≤ eccSecondEigenvalue Tᶜ`. -/
theorem eccSecondEigenvalue_compl_ge_treeT3_zero {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {T : SimpleGraph V} (hT : T.IsTree) (hV : 4 ≤ Fintype.card V)
    (hd : 3 ≤ T.diam) :
    eccSecondEigenvalue (treeT3 0 (Fintype.card V - 4))ᶜ ≤ eccSecondEigenvalue Tᶜ := by
  classical
  rcases (show T.diam = 3 ∨ 4 ≤ T.diam by omega) with hd3 | hd4
  · rw [eccSecondEigenvalue_compl_treeT3_zero_eq hV]
    exact eccSecondEigenvalue_compl_ge_of_diam_eq_three hT hd3
  · have hge2 : 2 ≤ eccSecondEigenvalue Tᶜ := by
      rw [eccSecondEigenvalue_compl_eq_two_mul_adjSecondEigenvalue hT hd4]
      linarith [one_le_adjSecondEigenvalue_of_four_le_diam hT hd4]
    exact (eccSecondEigenvalue_compl_treeT3_zero_lt_two hV).le.trans hge2

/-- **Equality characterization for minimum $\xi_2(T^c)$ in $\mathcal{T}_n^c$**: for every finite
tree `T` on `4 ≤ Fintype.card V` vertices with `3 ≤ T.diam`,
`eccSecondEigenvalue Tᶜ = eccSecondEigenvalue (treeT3 0 (Fintype.card V - 4))ᶜ` holds if and only
if `Nonempty (T ≃g treeT3 0 (Fintype.card V - 4))`. -/
theorem eccSecondEigenvalue_compl_eq_treeT3_zero_iff {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {T : SimpleGraph V} (hT : T.IsTree) (hV : 4 ≤ Fintype.card V)
    (hd : 3 ≤ T.diam) :
    eccSecondEigenvalue Tᶜ = eccSecondEigenvalue (treeT3 0 (Fintype.card V - 4))ᶜ ↔
      Nonempty (T ≃g treeT3 0 (Fintype.card V - 4)) := by
  classical
  refine ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ eccSecondEigenvalue_iso (complIsoOfIso φ)⟩
  rcases (show T.diam = 3 ∨ 4 ≤ T.diam by omega) with hd3 | hd4
  · rw [eccSecondEigenvalue_compl_treeT3_zero_eq hV] at heq
    exact (eccSecondEigenvalue_compl_eq_min_diam_three_iff hT hd3).mp heq
  · exfalso
    have hge2 : 2 ≤ eccSecondEigenvalue Tᶜ := by
      rw [eccSecondEigenvalue_compl_eq_two_mul_adjSecondEigenvalue hT hd4]
      linarith [one_le_adjSecondEigenvalue_of_four_le_diam hT hd4]
    linarith [eccSecondEigenvalue_compl_treeT3_zero_lt_two hV]

end GlobalMinSecondEigenvalue

/-! ### 3. Global Maximum of $\xi_2(T^c)$ in $\mathcal{T}_n^c$ and Errata Counterexamples -/

section GlobalMaxSecondEigenvalue

private lemma two_mul_sqrt_div_two_eq {x : ℝ} (hx : 0 ≤ x) :
    2 * Real.sqrt (x / 2) = Real.sqrt (2 * x) := by
  have h1 : 0 ≤ 2 * Real.sqrt (x / 2) := by positivity
  rw [← Real.sqrt_sq h1]
  congr 1
  rw [mul_pow, Real.sq_sqrt (div_nonneg hx zero_le_two)]
  ring

private lemma eccSecondEigenvalue_compl_diam_three_lt_sqrt_two_mul {n : ℕ} (hn : 4 ≤ n) :
    (if Even n then
        Real.sqrt (((4 * (n : ℝ) + 1) - Real.sqrt (72 * (n : ℝ) - 63)) / 2)
      else
        Real.sqrt (((4 * (n : ℝ) + 1) - Real.sqrt (72 * (n : ℝ) - 47)) / 2)) <
      Real.sqrt (2 * ((n : ℝ) - 3)) := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h13_lt : 13 < Real.sqrt (72 * (n : ℝ) - 63) :=
    (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  have h63_lt_47 : Real.sqrt (72 * (n : ℝ) - 63) < Real.sqrt (72 * (n : ℝ) - 47) :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have h47_le_lin : Real.sqrt (72 * (n : ℝ) - 47) ≤ 4 * (n : ℝ) + 1 := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    have hid :
        (4 * (n : ℝ) + 1) ^ 2 - (72 * (n : ℝ) - 47) =
          16 * ((n : ℝ) - 1) * ((n : ℝ) - 3) := by ring
    nlinarith
  have heven_lt :
      Real.sqrt (((4 * (n : ℝ) + 1) - Real.sqrt (72 * (n : ℝ) - 63)) / 2) <
        Real.sqrt (2 * ((n : ℝ) - 3)) :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hodd_lt_even :
      Real.sqrt (((4 * (n : ℝ) + 1) - Real.sqrt (72 * (n : ℝ) - 47)) / 2) <
        Real.sqrt (((4 * (n : ℝ) + 1) - Real.sqrt (72 * (n : ℝ) - 63)) / 2) :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith)
  split_ifs
  · exact heven_lt
  · exact hodd_lt_even.trans heven_lt

/-- **Upper bound on $\xi_2(T^c)$ in $\mathcal{T}_n^c$ outside the even-order Hofmeister family**:
for every finite tree `T` on `4 ≤ Fintype.card V` vertices with `3 ≤ T.diam` that is not isomorphic
to `endStarTree 5 (s - 1) (s - 1)` for any `1 ≤ s`,
`eccSecondEigenvalue Tᶜ ≤ √(2 * (Fintype.card V - 3))`. -/
theorem eccSecondEigenvalue_compl_le_sqrt_two_mul {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {T : SimpleGraph V} (hT : T.IsTree) (hV : 4 ≤ Fintype.card V)
    (hd : 3 ≤ T.diam)
    (hnot : ∀ s : ℕ, 1 ≤ s → ¬ Nonempty (T ≃g endStarTree 5 (s - 1) (s - 1))) :
    eccSecondEigenvalue Tᶜ ≤ Real.sqrt (2 * ((Fintype.card V : ℝ) - 3)) := by
  classical
  rcases (show T.diam = 3 ∨ 4 ≤ T.diam by omega) with hd3 | hd4
  · exact (eccSecondEigenvalue_compl_le_of_diam_eq_three hT hd3).trans
      (eccSecondEigenvalue_compl_diam_three_lt_sqrt_two_mul hV).le
  · have hV' : (4 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV
    rw [eccSecondEigenvalue_compl_eq_two_mul_adjSecondEigenvalue hT hd4,
      ← two_mul_sqrt_div_two_eq (by linarith)]
    exact mul_le_mul_of_nonneg_left (adjSecondEigenvalue_le_sqrt_div_two hT hV hnot) zero_le_two

/-- **Equality characterization for $\xi_2(T^c) = \sqrt{2(n - 3)}$ in $\mathcal{T}_n^c$**: for
every finite tree `T` on `4 ≤ Fintype.card V` vertices with `3 ≤ T.diam`,
`eccSecondEigenvalue Tᶜ = √(2 * (Fintype.card V - 3))` holds if and only if
`Fintype.card V = 2 * s + 3` for some `1 ≤ s` and `T` is isomorphic to
`endStarTree 4 (s - 1) (s - 1)`, `endStarTree 5 (s - 2) (s - 1)` (`2 ≤ s`), or
`endStarTree 6 (s - 2) (s - 2)` (`2 ≤ s`). -/
theorem eccSecondEigenvalue_compl_eq_sqrt_two_mul_iff {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {T : SimpleGraph V} (hT : T.IsTree) (hV : 4 ≤ Fintype.card V)
    (hd : 3 ≤ T.diam) :
    eccSecondEigenvalue Tᶜ = Real.sqrt (2 * ((Fintype.card V : ℝ) - 3)) ↔
      ∃ s : ℕ, 1 ≤ s ∧ Fintype.card V = 2 * s + 3 ∧
        (Nonempty (T ≃g endStarTree 4 (s - 1) (s - 1)) ∨
          (2 ≤ s ∧ Nonempty (T ≃g endStarTree 5 (s - 2) (s - 1))) ∨
          (2 ≤ s ∧ Nonempty (T ≃g endStarTree 6 (s - 2) (s - 2)))) := by
  classical
  have hV' : (4 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV
  refine ⟨fun heq ↦ ?_, fun ⟨s, hs, hcard, hiso⟩ ↦ ?_⟩
  · rcases (show T.diam = 3 ∨ 4 ≤ T.diam by omega) with hd3 | hd4
    · exfalso
      linarith [eccSecondEigenvalue_compl_le_of_diam_eq_three hT hd3,
        eccSecondEigenvalue_compl_diam_three_lt_sqrt_two_mul hV]
    · rw [eccSecondEigenvalue_compl_eq_two_mul_adjSecondEigenvalue hT hd4,
        ← two_mul_sqrt_div_two_eq (by linarith)] at heq
      exact (adjSecondEigenvalue_eq_sqrt_div_two_iff hT hV).mp (by linarith)
  · have hd4 : 4 ≤ T.diam := by
      rcases hiso with h | ⟨_, h⟩ | ⟨_, h⟩
      · obtain ⟨φ⟩ := h; rw [← iso_diam_eq φ, diam_endStarTree (by decide)]
      · obtain ⟨φ⟩ := h; rw [← iso_diam_eq φ, diam_endStarTree (by decide)]; omega
      · obtain ⟨φ⟩ := h; rw [← iso_diam_eq φ, diam_endStarTree (by decide)]; omega
    rw [eccSecondEigenvalue_compl_eq_two_mul_adjSecondEigenvalue hT hd4,
      ← two_mul_sqrt_div_two_eq (by linarith),
      (adjSecondEigenvalue_eq_sqrt_div_two_iff hT hV).mpr ⟨s, hs, hcard, hiso⟩]

/-- **Exact $\xi_2(T^c)$ for the even-order Hofmeister extremal family**: for every `1 ≤ s`,
`eccSecondEigenvalue (endStarTree 5 (s - 1) (s - 1))ᶜ = 2 * hofmeisterRoot s`. -/
theorem eccSecondEigenvalue_compl_endStarTree_five_eq_two_mul_hofmeisterRoot
    {s : ℕ} (hs : 1 ≤ s) :
    eccSecondEigenvalue (endStarTree 5 (s - 1) (s - 1))ᶜ = 2 * hofmeisterRoot s := by
  classical
  have htree : (endStarTree 5 (s - 1) (s - 1)).IsTree := isTree_endStarTree 5 (s - 1) (s - 1)
  have hd4 : 4 ≤ (endStarTree 5 (s - 1) (s - 1)).diam := by
    rw [diam_endStarTree (by decide)]; omega
  rw [eccSecondEigenvalue_compl_eq_two_mul_adjSecondEigenvalue htree hd4,
    adjSecondEigenvalue_endStarTree_five_eq_hofmeisterRoot hs]

/-- **Isomorphism-invariant evaluation and strict inequality for the even-order Hofmeister extremal
family**: if `1 ≤ s` and `T ≃g endStarTree 5 (s - 1) (s - 1)`, then
`eccSecondEigenvalue Tᶜ = 2 * hofmeisterRoot s` and
`√(2 * (Fintype.card V - 3)) < eccSecondEigenvalue Tᶜ`, where `hofmeisterRoot s` is the unique
positive root of `hofmeisterCubic s` ($x^3 + x^2 - (s + 1)x - s = 0$). -/
theorem eccSecondEigenvalue_compl_eq_two_mul_hofmeisterRoot_of_iso
    {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {T : SimpleGraph V} {s : ℕ} (hs : 1 ≤ s)
    (hiso : Nonempty (T ≃g endStarTree 5 (s - 1) (s - 1))) :
    eccSecondEigenvalue Tᶜ = 2 * hofmeisterRoot s ∧
      Real.sqrt (2 * ((Fintype.card V : ℝ) - 3)) < eccSecondEigenvalue Tᶜ := by
  obtain ⟨φ⟩ := hiso
  have heq : eccSecondEigenvalue Tᶜ = 2 * hofmeisterRoot s := by
    rw [eccSecondEigenvalue_iso (complIsoOfIso φ),
      eccSecondEigenvalue_compl_endStarTree_five_eq_two_mul_hofmeisterRoot hs]
  refine ⟨heq, ?_⟩
  have hcard : Fintype.card V = 2 * s + 4 := by
    rw [Fintype.card_congr φ.toEquiv, card_endStarVertex]; omega
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsqrt_eq :
      Real.sqrt (2 * ((Fintype.card V : ℝ) - 3)) =
        2 * Real.sqrt (((2 * (s : ℝ) + 4) - 3) / 2) := by
    rw [hcard, ← two_mul_sqrt_div_two_eq (by push_cast; linarith)]
    push_cast; rfl
  rw [heq, hsqrt_eq]
  exact mul_lt_mul_of_pos_left (sqrt_lt_hofmeisterRoot hs) zero_lt_two

private lemma submatrix_four_eccMatrix_pathGraph_thirteen :
    ∃ f : Fin 4 ↪ Fin 13,
      (eccMatrix (pathGraph 13)).submatrix f f =
        Matrix.of ![![(0 : ℝ), 0, 11, 12], ![0, 0, 0, 11], ![11, 0, 0, 0], ![12, 11, 0, 0]] := by
  let g : Fin 4 → Fin 13 := ![0, 1, 11, 12]
  have hg_inj : Function.Injective g := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [g] at hij <;> rfl
  refine ⟨⟨g, hg_inj⟩, ?_⟩
  have htree : (pathGraph 13).IsTree := isTree_pathGraph_add_one 12
  have hconn : (pathGraph 13).Connected := htree.connected
  have hd012 : (pathGraph 13).dist (0 : Fin 13) (12 : Fin 13) = (pathGraph 13).diam := by
    rw [dist_pathGraph, diam_pathGraph]; decide
  have hecc : ∀ x : Fin 13, (pathGraph 13).eccent x = ((max x.1 (12 - x.1) : ℕ) : ℕ∞) := fun x ↦ by
    rw [isTree_eccent_eq_max_dist_endpoints htree hd012 x, dist_pathGraph, dist_pathGraph]
    congr 2; have := x.2; omega
  ext i j
  rw [Matrix.submatrix_apply]
  change eccMatrix (pathGraph 13) (g i) (g j) = _
  have hed : (pathGraph 13).edist (g i) (g j) =
      ((((g i).1 : ℤ) - ((g j).1 : ℤ)).natAbs : ℕ∞) := by
    rw [← (hconn (g i) (g j)).coe_dist_eq_edist, dist_pathGraph]
  have hmin :
      min ((max (g i).1 (12 - (g i).1) : ℕ) : ℕ∞) ((max (g j).1 (12 - (g j).1) : ℕ) : ℕ∞) =
        ((min (max (g i).1 (12 - (g i).1)) (max (g j).1 (12 - (g j).1)) : ℕ) : ℕ∞) := by
    rcases le_total (max (g i).1 (12 - (g i).1)) (max (g j).1 (12 - (g j).1)) with h | h
    · rw [min_eq_left h, min_eq_left (Nat.cast_le.mpr h)]
    · rw [min_eq_right h, min_eq_right (Nat.cast_le.mpr h)]
  simp only [eccMatrix_apply_of_connected hconn, hed, hecc (g i), hecc (g j), hmin, Nat.cast_inj,
    dist_pathGraph, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> norm_num [g]

/-- **Errata counterexample for the uncomplemented typo $\xi_2(T) \le \sqrt{2(n - 3)}$**: on
`pathGraph 13` (`n = 13`, a tree with connected complement not isomorphic to
`endStarTree 5 (s - 1) (s - 1)` for any `1 ≤ s`), the complemented bound
`eccSecondEigenvalue (pathGraph 13)ᶜ ≤ √20` holds, whereas the printed uncomplemented inequality
fails strictly since `√20 < -6 + √157 ≤ eccSecondEigenvalue (pathGraph 13)`. -/
theorem counterexample_thm_4_3_uncomplemented :
    (pathGraph 13).IsTree ∧
      (pathGraph 13)ᶜ.Connected ∧
      (∀ s : ℕ, 1 ≤ s → ¬ Nonempty (pathGraph 13 ≃g endStarTree 5 (s - 1) (s - 1))) ∧
      eccSecondEigenvalue (pathGraph 13)ᶜ ≤
        Real.sqrt (2 * ((Fintype.card (Fin 13) : ℝ) - 3)) ∧
      Real.sqrt (2 * ((Fintype.card (Fin 13) : ℝ) - 3)) <
        eccSecondEigenvalue (pathGraph 13) := by
  have htree : (pathGraph 13).IsTree := isTree_pathGraph_add_one 12
  have hd : 3 ≤ (pathGraph 13).diam := by rw [diam_pathGraph]; decide
  have hconn : (pathGraph 13)ᶜ.Connected :=
    (compl_connected_iff_three_le_diam htree (by decide)).mpr hd
  have hnot : ∀ s : ℕ, 1 ≤ s → ¬ Nonempty (pathGraph 13 ≃g endStarTree 5 (s - 1) (s - 1)) := by
    intro s hs ⟨φ⟩
    have hc := Fintype.card_congr φ.toEquiv
    rw [Fintype.card_fin, card_endStarVertex] at hc; omega
  refine ⟨htree, hconn, hnot,
    eccSecondEigenvalue_compl_le_sqrt_two_mul htree (by decide) hd hnot, ?_⟩
  obtain ⟨f, hf⟩ := submatrix_four_eccMatrix_pathGraph_thirteen
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![(0 : ℝ), 0, 11, 12], ![0, 0, 0, 11], ![11, 0, 0, 0], ![12, 11, 0, 0]]
  have hM : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M])
  let r₁ : ℝ := 6 + Real.sqrt 157
  let r₂ : ℝ := -6 + Real.sqrt 157
  have hsqrt157_gt : 11 < Real.sqrt 157 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hsqrt20_lt : Real.sqrt (2 * ((Fintype.card (Fin 13) : ℝ) - 3)) < 5 := by
    rw [Fintype.card_fin]; exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hr2_gt : Real.sqrt (2 * ((Fintype.card (Fin 13) : ℝ) - 3)) < r₂ := by
    dsimp [r₂]; linarith
  have hchar : M.charpoly = (X - C r₁) * (X + C r₁) * (X - C r₂) * (X + C r₂) := by
    have hdet : M.charpoly = X ^ 4 - C 386 * X ^ 2 + C 14641 := by
      rw [Matrix.charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_four]
      simp only [Fin.isValue, Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one,
        Fin.val_two, Fin.succAbove_zero]
      have h00 : M.charmatrix 0 0 = X := by simp [Matrix.charmatrix_apply_eq, M]
      have h01 : M.charmatrix 0 1 = 0 := by
        rw [Matrix.charmatrix_apply_ne _ _ _ (by decide)]; simp [M]
      have h02 : M.charmatrix 0 2 = -C 11 := by
        rw [Matrix.charmatrix_apply_ne _ _ _ (by decide)]; simp [M]
      have h03 : M.charmatrix 0 3 = -C 12 := by
        rw [Matrix.charmatrix_apply_ne _ _ _ (by decide)]; simp [M]
      rw [h00, h01, h02, h03]
      simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, Fin.isValue,
        Fin.castSucc_lt_iff_succ_le]
      norm_num [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, M]
      simp only [map_ofNat]; ring
    have hsq157 : Real.sqrt 157 ^ 2 = 157 := Real.sq_sqrt (by norm_num)
    have hr_sum : r₁ ^ 2 + r₂ ^ 2 = 386 := by dsimp [r₁, r₂]; linear_combination 2 * hsq157
    have hr_mul : r₁ ^ 2 * r₂ ^ 2 = 14641 := by
      have hmul : r₁ * r₂ = 121 := by dsimp [r₁, r₂]; linear_combination hsq157
      calc r₁ ^ 2 * r₂ ^ 2 = (r₁ * r₂) ^ 2 := by ring
        _ = 14641 := by rw [hmul]; norm_num
    have hrhs :
        (X - C r₁) * (X + C r₁) * (X - C r₂) * (X + C r₂) =
          X ^ 4 - C (r₁ ^ 2 + r₂ ^ 2) * X ^ 2 + C (r₁ ^ 2 * r₂ ^ 2) := by
      simp only [map_add, map_mul, map_pow]; ring
    rw [hdet, hrhs, hr_sum, hr_mul]
  have hroots : M.charpoly.roots = {r₁, r₂, -r₂, -r₁} := by
    rw [hchar]
    have h1 : (X - C r₁ : ℝ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero _
    have h2 : (X + C r₁ : ℝ[X]) ≠ 0 := by
      rw [← sub_neg_eq_add, ← map_neg]; exact Polynomial.X_sub_C_ne_zero _
    have h3 : (X - C r₂ : ℝ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero _
    have h4 : (X + C r₂ : ℝ[X]) ≠ 0 := by
      rw [← sub_neg_eq_add, ← map_neg]; exact Polynomial.X_sub_C_ne_zero _
    rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4),
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h1 h2) h3),
      Polynomial.roots_mul (mul_ne_zero h1 h2), Polynomial.roots_X_sub_C,
      show (X + C r₁ : ℝ[X]) = X - C (-r₁) by simp [sub_neg_eq_add],
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
      show (X + C r₂ : ℝ[X]) = X - C (-r₂) by simp [sub_neg_eq_add],
      Polynomial.roots_X_sub_C]
    simp only [Multiset.insert_eq_cons]; ext x
    simp only [Multiset.count_add, Multiset.count_cons, Multiset.count_singleton]; ring
  classical
  have hcount : (Finset.univ.filter fun i : Fin 4 ↦ r₂ ≤ hM.eigenvalues₀ i).card = 2 := by
    have hmap : M.charpoly.roots =
        (Finset.univ : Finset (Fin (Fintype.card (Fin 4)))).val.map hM.eigenvalues₀ := by
      simpa using hM.roots_charpoly_eq_eigenvalues₀
    have hfilt : (M.charpoly.roots.filter (fun x ↦ r₂ ≤ x)).card =
        (Finset.univ.filter fun i : Fin 4 ↦ r₂ ≤ hM.eigenvalues₀ i).card := by
      rw [hmap, Multiset.filter_map, Multiset.card_map, Finset.card_def, Finset.filter_val]
      congr 1
    rw [← hfilt, hroots]
    have h_r1 : r₂ ≤ r₁ := by dsimp [r₁, r₂]; linarith
    have h_nr2 : ¬ (r₂ ≤ -r₂) := by dsimp [r₂]; linarith
    have hlt_nr1 : -r₁ < r₂ := by dsimp [r₁, r₂]; linarith
    simp [Multiset.insert_eq_cons, h_r1, h_nr2, hlt_nr1]
  have hr2_le : r₂ ≤ hM.eigenvalues₀ ⟨1, by decide⟩ := by
    by_contra! hlt_1
    have hsub :
        (Finset.univ.filter fun i : Fin 4 ↦ r₂ ≤ hM.eigenvalues₀ i) ⊆ {⟨0, by decide⟩} := by
      intro i hi
      by_cases hi0 : i = ⟨0, by decide⟩
      · simp [hi0]
      · have hi0' : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
        have hi1 : (⟨1, by decide⟩ : Fin (Fintype.card (Fin 4))) ≤ i :=
          Fin.mk_le_mk.mpr (Nat.one_le_iff_ne_zero.mpr hi0')
        linarith [hM.eigenvalues₀_antitone hi1, (Finset.mem_filter.mp hi).2]
    have hcard_le :
        (Finset.univ.filter fun i : Fin 4 ↦ r₂ ≤ hM.eigenvalues₀ i).card ≤ 1 :=
      (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
    omega
  have hH : (eccMatrix (pathGraph 13)).IsHermitian := isHermitian_eccMatrix (pathGraph 13)
  have hinter := hH.eigenvalues₀_submatrix_le f ⟨1, by decide⟩
  have hsub_eq :
      (hH.submatrix f).eigenvalues₀ ⟨1, by decide⟩ = hM.eigenvalues₀ ⟨1, by decide⟩ := by
    congr 1
  have hfull_eq :
      hH.eigenvalues₀ (Fin.castLE (Fintype.card_le_of_embedding f) ⟨1, by decide⟩) =
        eccSecondEigenvalue (pathGraph 13) := by
    have heq := congrArg hH.eigenvalues₀ (Fin.ext rfl :
      Fin.castLE (Fintype.card_le_of_embedding f) ⟨1, by decide⟩ = ⟨1, by decide⟩)
    rw [heq, eccSecondEigenvalue_def, eccEigenvalues_def]
  rw [hsub_eq, hfull_eq] at hinter
  exact hr2_gt.trans_le (hr2_le.trans hinter)

/-- **Errata counterexample for the misprinted cubic $x^3 + x^2 - (s + 1) - s = 0$**: on
`endStarTree 5 0 0` (`s = 1`, `n = 6`, isomorphic to $P_6$),
`eccSecondEigenvalue (endStarTree 5 0 0)ᶜ = 2 * hofmeisterRoot 1 > √6`, whereas for every positive
solution `x` of `x^3 + x^2 - (1 + 1) - 1 = 0`,
`2 * x < √6 < eccSecondEigenvalue (endStarTree 5 0 0)ᶜ`. -/
theorem counterexample_thm_4_3_misprinted_cubic :
    (endStarTree 5 0 0).IsTree ∧
      (endStarTree 5 0 0)ᶜ.Connected ∧
      Fintype.card (EndStarVertex 5 0 0) = 6 ∧
      eccSecondEigenvalue (endStarTree 5 0 0)ᶜ = 2 * hofmeisterRoot 1 ∧
      ∀ x : ℝ, 0 < x → x ^ 3 + x ^ 2 - ((1 : ℝ) + 1) - (1 : ℝ) = 0 →
        2 * x < Real.sqrt (2 * ((Fintype.card (EndStarVertex 5 0 0) : ℝ) - 3)) ∧
          2 * x < eccSecondEigenvalue (endStarTree 5 0 0)ᶜ := by
  have hcard : Fintype.card (EndStarVertex 5 0 0) = 6 := by rw [card_endStarVertex]
  have hiso := eccSecondEigenvalue_compl_eq_two_mul_hofmeisterRoot_of_iso
    (T := endStarTree 5 0 0) (s := 1) le_rfl ⟨Iso.refl⟩
  refine ⟨isTree_endStarTree 5 0 0, connected_compl_endStarTree (by decide) 0 0, hcard, hiso.1,
    fun x hx hmis ↦ ?_⟩
  have hlt_sqrt : 2 * x < Real.sqrt (2 * ((Fintype.card (EndStarVertex 5 0 0) : ℝ) - 3)) := by
    rw [hcard]
    by_contra! hge
    have hx_gt_one : 1 < x := by
      have h2_lt : (2 : ℝ) < Real.sqrt (2 * (((6 : ℕ) : ℝ) - 3)) :=
        (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
      linarith
    have hx_sq : 3 / 2 ≤ x ^ 2 := by
      have hsq := mul_self_le_mul_self (by positivity) hge
      rw [← sq, ← sq, Real.sq_sqrt (by norm_num)] at hsq
      norm_num at hsq; linarith
    nlinarith
  exact ⟨hlt_sqrt, hlt_sqrt.trans hiso.2⟩

end GlobalMaxSecondEigenvalue

/-! ### 4. Nordhaus–Gaddum Lower Bound for $\xi_2(T) + \xi_2(T^c)$ and Witnesses -/

section NordhausGaddumSecondEigenvalue

private lemma treeT3_compl_zero_disc_eq (n : ℕ) :
    (4 * (n : ℝ) + 1) ^ 2 - 64 * ((n : ℝ) - 3) =
      16 * (n : ℝ) ^ 2 - 56 * (n : ℝ) + 193 := by
  ring

/-- **Nordhaus–Gaddum sharp lower bound for $\xi_2(T) + \xi_2(T^c)$**: for every finite tree `T`
on `n = Fintype.card V ≥ 4` vertices with connected complement (`3 ≤ T.diam`),
`√((13n - 35 - √(169n^2 - 974n + 1417)) / 2) + √((4n + 1 - √(16n^2 - 56n + 193)) / 2) ≤
eccSecondEigenvalue T + eccSecondEigenvalue Tᶜ`. -/
theorem eccSecondEigenvalue_add_compl_ge {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {T : SimpleGraph V} (hT : T.IsTree) (hV : 4 ≤ Fintype.card V) (hd : 3 ≤ T.diam) :
    Real.sqrt
        ((13 * (Fintype.card V : ℝ) - 35 -
            Real.sqrt (169 * (Fintype.card V : ℝ) ^ 2 - 974 * (Fintype.card V : ℝ) + 1417)) / 2) +
      Real.sqrt
        ((4 * (Fintype.card V : ℝ) + 1 -
            Real.sqrt (16 * (Fintype.card V : ℝ) ^ 2 - 56 * (Fintype.card V : ℝ) + 193)) / 2) ≤
      eccSecondEigenvalue T + eccSecondEigenvalue Tᶜ := by
  have h1 := eccSecondEigenvalue_ge_treeT3_zero_of_three_le_diam hT hV hd
  have h2 := eccSecondEigenvalue_compl_ge_treeT3_zero hT hV hd
  rw [eccSecondEigenvalue_treeT3_zero hV] at h1
  rw [eccSecondEigenvalue_compl_treeT3_zero_eq hV, treeT3_compl_zero_disc_eq] at h2
  exact add_le_add h1 h2

/-- **Equality characterization for `eccSecondEigenvalue_add_compl_ge`**: for every finite tree `T`
on `n = Fintype.card V ≥ 4` vertices with `3 ≤ T.diam`, equality holds in
`eccSecondEigenvalue_add_compl_ge` if and only if
`Nonempty (T ≃g treeT3 0 (Fintype.card V - 4))`. -/
theorem eccSecondEigenvalue_add_compl_eq_iff {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {T : SimpleGraph V} (hT : T.IsTree) (hV : 4 ≤ Fintype.card V)
    (hd : 3 ≤ T.diam) :
    eccSecondEigenvalue T + eccSecondEigenvalue Tᶜ =
        Real.sqrt
          ((13 * (Fintype.card V : ℝ) - 35 -
              Real.sqrt (169 * (Fintype.card V : ℝ) ^ 2 -
                974 * (Fintype.card V : ℝ) + 1417)) / 2) +
        Real.sqrt
          ((4 * (Fintype.card V : ℝ) + 1 -
              Real.sqrt (16 * (Fintype.card V : ℝ) ^ 2 -
                56 * (Fintype.card V : ℝ) + 193)) / 2) ↔
      Nonempty (T ≃g treeT3 0 (Fintype.card V - 4)) := by
  rw [← eccSecondEigenvalue_treeT3_zero hV, ← treeT3_compl_zero_disc_eq,
    ← eccSecondEigenvalue_compl_treeT3_zero_eq hV]
  refine ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ by
    rw [eccSecondEigenvalue_iso φ, eccSecondEigenvalue_iso (complIsoOfIso φ)]⟩
  have h1 := eccSecondEigenvalue_ge_treeT3_zero_of_three_le_diam hT hV hd
  have h2 := eccSecondEigenvalue_compl_ge_treeT3_zero hT hV hd
  exact (eccSecondEigenvalue_compl_eq_treeT3_zero_iff hT hV hd).mp (by linarith)

/-- Active equality witness at `n = 5` on `treeT3 0 1` ($T_{5,3}^{0,1}$): attains both the global
minimum of $\xi_2(T^c)$ (`√((21 - √313) / 2)`) and the Nordhaus–Gaddum lower bound. -/
theorem eccSecondEigenvalue_add_compl_treeT3_zero_one_witness :
    (treeT3 0 1).IsTree ∧
      Fintype.card (EndStarVertex 3 0 1) = 5 ∧
      (treeT3 0 1).diam = 3 ∧
      eccSecondEigenvalue (treeT3 0 1)ᶜ = Real.sqrt ((21 - Real.sqrt 313) / 2) ∧
      eccSecondEigenvalue (treeT3 0 1) + eccSecondEigenvalue (treeT3 0 1)ᶜ =
        Real.sqrt ((30 - Real.sqrt 772) / 2) + Real.sqrt ((21 - Real.sqrt 313) / 2) := by
  have hc : eccSecondEigenvalue (treeT3 0 1)ᶜ = Real.sqrt ((21 - Real.sqrt 313) / 2) := by
    refine (eccSecondEigenvalue_compl_treeT3_zero_eq (n := 5) (by decide)).trans ?_
    congr 1; norm_num
  have ht : eccSecondEigenvalue (treeT3 0 1) = Real.sqrt ((30 - Real.sqrt 772) / 2) := by
    refine (eccSecondEigenvalue_treeT3_zero (n := 5) (by decide)).trans ?_
    congr 1; norm_num
  exact ⟨isTree_endStarTree 3 0 1, by rw [card_endStarVertex],
    diam_endStarTree (by decide) 0 1, hc, by rw [ht, hc]⟩

/-- Active odd-order maximum witness at `n = 5` on `endStarTree 4 0 0` ($D_{5,4}^{0,0} \cong P_5$,
`s = 1`): attains `eccSecondEigenvalue (endStarTree 4 0 0)ᶜ = √(2 * (5 - 3)) = 2` and satisfies the
strict Nordhaus–Gaddum inequality. -/
theorem endStarTree_four_zero_zero_compl_max_witness :
    (endStarTree 4 0 0).IsTree ∧
      Fintype.card (EndStarVertex 4 0 0) = 5 ∧
      (endStarTree 4 0 0).diam = 4 ∧
      (∀ s : ℕ, 1 ≤ s → ¬ Nonempty (endStarTree 4 0 0 ≃g endStarTree 5 (s - 1) (s - 1))) ∧
      eccSecondEigenvalue (endStarTree 4 0 0)ᶜ = 2 ∧
      eccSecondEigenvalue (treeT3 0 1) + eccSecondEigenvalue (treeT3 0 1)ᶜ <
        eccSecondEigenvalue (endStarTree 4 0 0) + eccSecondEigenvalue (endStarTree 4 0 0)ᶜ := by
  have htree : (endStarTree 4 0 0).IsTree := isTree_endStarTree 4 0 0
  have hcard : Fintype.card (EndStarVertex 4 0 0) = 5 := by rw [card_endStarVertex]
  have hdiam : (endStarTree 4 0 0).diam = 4 := diam_endStarTree (by decide) 0 0
  have hnot : ∀ s : ℕ, 1 ≤ s → ¬ Nonempty (endStarTree 4 0 0 ≃g endStarTree 5 (s - 1) (s - 1)) := by
    intro s hs ⟨φ⟩
    have hc := Fintype.card_congr φ.toEquiv
    rw [hcard, card_endStarVertex] at hc; omega
  have hmax : eccSecondEigenvalue (endStarTree 4 0 0)ᶜ = 2 := by
    have heq := (eccSecondEigenvalue_compl_eq_sqrt_two_mul_iff htree
      (by rw [hcard]; decide) (by omega)).mpr ⟨1, le_rfl, hcard, Or.inl ⟨Iso.refl⟩⟩
    rw [heq, hcard, show (2 * (((5 : ℕ) : ℝ) - 3)) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hlt1 : eccSecondEigenvalue (treeT3 0 1) < eccSecondEigenvalue (endStarTree 4 0 0) :=
    (eccSecondEigenvalue_treeT3_zero_lt_sqrt_two (n := 5) (by decide)).trans
      (sqrt_two_lt_eccSecondEigenvalue_of_four_le_diam htree (by omega))
  have hlt2 : eccSecondEigenvalue (treeT3 0 1)ᶜ < eccSecondEigenvalue (endStarTree 4 0 0)ᶜ := by
    have h := eccSecondEigenvalue_compl_treeT3_zero_lt_two (n := 5) (by decide)
    rw [hmax]; exact h
  exact ⟨htree, hcard, hdiam, hnot, hmax, add_lt_add hlt1 hlt2⟩

/-- Active diameter-$3$ ordering and balanced-maximum witness at `n = 6` on `treeT3 1 1`
($T_{6,3}^{1,1}$): strictly exceeds `eccSecondEigenvalue (treeT3 0 2)ᶜ`, attains the even-order
diameter-$3$ maximum `√((25 - √369) / 2)`, and lies strictly below `√(2 * (6 - 3)) = √6`. -/
theorem treeT3_one_one_compl_diam_three_max_witness :
    (treeT3 1 1).IsTree ∧
      Fintype.card (EndStarVertex 3 1 1) = 6 ∧
      (treeT3 1 1).diam = 3 ∧
      eccSecondEigenvalue (treeT3 0 2)ᶜ < eccSecondEigenvalue (treeT3 1 1)ᶜ ∧
      eccSecondEigenvalue (treeT3 1 1)ᶜ = Real.sqrt ((25 - Real.sqrt 369) / 2) ∧
      eccSecondEigenvalue (treeT3 1 1)ᶜ < Real.sqrt 6 := by
  have hmono : eccSecondEigenvalue (treeT3 0 2)ᶜ < eccSecondEigenvalue (treeT3 1 1)ᶜ :=
    eccSecondEigenvalue_compl_treeT3_strictMono (n := 6) (by decide) (by decide) (by decide)
      (by decide)
  have hbal : eccSecondEigenvalue (treeT3 1 1)ᶜ = Real.sqrt ((25 - Real.sqrt 369) / 2) := by
    have h := eccSecondEigenvalue_compl_treeT3_balanced_eq (n := 6) (by decide)
    simp only [Nat.reduceSub, Nat.reduceDiv, show Even 6 from ⟨3, rfl⟩, ↓reduceIte] at h
    exact h.trans (by congr 1; norm_num)
  have hlt6 : eccSecondEigenvalue (treeT3 1 1)ᶜ < Real.sqrt 6 := by
    have hlt := eccSecondEigenvalue_compl_diam_three_lt_sqrt_two_mul (n := 6) (by decide)
    simp only [show Even 6 from ⟨3, rfl⟩, ↓reduceIte] at hlt
    rw [hbal]
    convert hlt using 2 <;> norm_num
  exact ⟨isTree_endStarTree 3 1 1, by rw [card_endStarVertex],
    diam_endStarTree (by decide) 1 1, hmono, hbal, hlt6⟩

end NordhausGaddumSecondEigenvalue

end Papers.arxiv_2301_01708
