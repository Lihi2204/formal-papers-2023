module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Om Prakash, Shikha Patel, Habibul Islam,
   "$\mathbb{F}_q\mathcal{R}$-skew cyclic codes and their application to quantum codes",
   arXiv:2305.10404 (v1), https://arxiv.org/abs/2305.10404. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_10404.GrayMap
public import Papers.arxiv_2305_10404.QuantumCSS
public import Papers.arxiv_2305_10404.Section4Example

/-!
# Skew Dual-Containing Codes and Quantum Code Constructions

Formalization of the dual-containing criteria and CSS quantum code constructions in Section 5 of
Om Prakash, Shikha Patel, and Habibul Islam, *"$\mathbb{F}_q\mathcal{R}$-skew cyclic codes and
their application to quantum codes"* (`arXiv:2305.10404v1`), under standard Lean axioms:

1. **Skew adjoint $h^\dagger$ and Euclidean dual of skew cyclic codes**: `skewDagger`, its
   coefficient and degree API, right-divisor witness `exists_mul_skewDagger_eq_X_pow_sub_one`, and
   $\mathcal{C}^\perp = \langle h^\dagger(x) \rangle$ (`euclideanDual_skewCyclicCodeOfGenPoly`).
2. **Lemma 4 (`\label{thm constadual}`)**: `toSkewPoly`, identification of skew cyclic codes
   with cyclic codes when $\gcd(\alpha, k) = 1$
   (`skewCyclicCodeOfGenPoly_toSkewPoly_eq_cyclicCodeOfGenPoly`), and the dual-containing
   equivalence $\mathcal{C}^\perp \subseteq \mathcal{C} \iff f(x) f^*(x) \mid x^\alpha - 1$
   (`cyclicCodeOfGenPoly_dual_le_iff` and `skewCyclicCodeOfGenPoly_toSkewPoly_dual_le_iff`).
3. **Lemma 5 (`\label{lemm dualcyc}`)**: right-divisibility criterion
   $\mathcal{C}^\perp \subseteq \mathcal{C} \iff \exists q,\, q(x)(x^\alpha - 1) =
   h^\dagger(x) h(x)$ (`skewCyclicCodeOfGenPoly_dual_le_iff`).
4. **Theorem 5.1 (`\label{dualcon}`)**: componentwise right-divisibility characterization of
   $\mathcal{C}^\perp \subseteq \mathcal{C}$ for separable $\mathbb{F}_q\mathcal{R}$-skew cyclic
   codes (`mixedDual_le_skewCyclicProd_iff`).
5. **Theorem 5.2 (`\label{thquantum}`) & Corollary 2 (`\label{coro-quantum}`)**: existence of
   CSS quantum codes $[[\alpha + 2\beta, 2k - (\alpha + 2\beta), d]]_q$ from Gray images of
   dual-containing $\mathbb{F}_q\mathcal{R}$-skew cyclic codes (`quantum_code_of_skew_rightDvd`,
   `quantum_code_of_cyclic_and_skew_rightDvd`, `quantum_code_of_toSkewPoly_and_skew_rightDvd`),
   together with the lower bound $d_H \le d$ when $\alpha + 2\beta < 2k$ and an explicit self-dual
   boundary witness ($2k = \alpha + 2\beta$) where $d = 0 < d_H$
   (`selfDualZeroQuantumDimCounterexample`).
6. **Remark 1 on length parity**: arbitrary positive length realization $\alpha + 2\beta = N$
   including odd $N$, and enumeration of the $31$ length-$60$ decompositions vs. the unique
   purely $\mathcal{R}$-code length $\beta = 30$.

## Main declarations

* `Papers.arxiv_2305_10404.skewDagger`,
  `Papers.arxiv_2305_10404.mul_skewDagger_eq_X_pow_sub_one`,
  `Papers.arxiv_2305_10404.exists_mul_skewDagger_eq_X_pow_sub_one`,
  `Papers.arxiv_2305_10404.euclideanDual_skewCyclicCodeOfGenPoly`.
* `Papers.arxiv_2305_10404.toSkewPoly`,
  `Papers.arxiv_2305_10404.skewCyclicCodeOfGenPoly_toSkewPoly_eq_cyclicCodeOfGenPoly`,
  `Papers.arxiv_2305_10404.cyclicCodeOfGenPoly_dual_le_iff`,
  `Papers.arxiv_2305_10404.skewCyclicCodeOfGenPoly_toSkewPoly_dual_le_iff`.
* `Papers.arxiv_2305_10404.skewCyclicCodeOfGenPoly_dual_le_iff`,
  `Papers.arxiv_2305_10404.mixedDual_le_skewCyclicProd_iff`.
* `Papers.arxiv_2305_10404.HasMixedGrayCSSCode`,
  `Papers.arxiv_2305_10404.hasMixedGrayCSSCode_iff`,
  `Papers.arxiv_2305_10404.quantum_code_of_skew_rightDvd`,
  `Papers.arxiv_2305_10404.quantum_code_of_cyclic_and_skew_rightDvd`,
  `Papers.arxiv_2305_10404.quantum_code_of_toSkewPoly_and_skew_rightDvd`,
  `Papers.arxiv_2305_10404.selfDualZeroQuantumDimCounterexample`.
* `Papers.arxiv_2305_10404.exists_mixed_length_eq`,
  `Papers.arxiv_2305_10404.not_exists_two_mul_eq_of_odd`,
  `Papers.arxiv_2305_10404.two_mul_eq_sixty_iff`,
  `Papers.arxiv_2305_10404.natCard_mixed_length_sixty`.

## Source correspondence & formalization notes

* `Quantum_codes_from_FqR-skew_cyclic_codes.tex`:
  Section 5, line 372 ($h^\dagger$ and dual skew cyclic generator), Lemma 4
  (`\label{thm constadual}`, lines 373–377), Lemma 5 (`\label{lemm dualcyc}`, lines 379–381),
  Theorem 5.1 (`\label{dualcon}`, lines 383–390), Theorem 5.2 (`\label{thquantum}`,
  lines 392–398), Corollary 2 (`\label{coro-quantum}`, lines 400–402), and Remark 1
  (lines 403–410).
* Note: In `arXiv:2305.10404v1`, Section 5, Theorem 5.2 (lines 392–398) and Corollary 2
  (lines 400–402) denote the CSS quantum code distance by $d_H$ (the classical Hamming distance
  of $\varphi(\mathcal{C})$). By Lemma 3 (`\label{lemma css}`, lines 369–371), the true CSS distance
  is $d = \min\{w(v) : v \in \varphi(\mathcal{C}) \setminus \varphi(\mathcal{C})^\perp\}$, which
  satisfies $d_H \le d$ whenever $\alpha + 2\beta < 2k$ (when $\varphi(\mathcal{C})^\perp
  \subsetneq \varphi(\mathcal{C})$), whereas in the self-dual boundary case $2k = \alpha + 2\beta$
  one has $d = 0 < d_H$ (`selfDualZeroQuantumDimCounterexample`).
-/

@[expose] public section

open Matrix TauCeti TauCeti.OreExtension
open scoped Polynomial

namespace Papers.arxiv_2305_10404

/-! ### 1. Skew adjoint $h^\dagger$ and Euclidean dual of a skew cyclic code (line 372) -/

section SkewDaggerDefs

variable {S : Type*} [Semiring S]

private lemma ringHom_iterate_map_zero (Φ : S →+* S) (k : ℕ) : Φ^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]

private lemma ringHom_iterate_map_sum (Φ : S →+* S) (k : ℕ) {ι : Type*} (s : Finset ι)
    (f : ι → S) : Φ^[k] (∑ i ∈ s, f i) = ∑ i ∈ s, Φ^[k] (f i) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, map_sum]

private lemma ringHom_iterate_map_mul (Φ : S →+* S) (k : ℕ) (a b : S) :
    Φ^[k] (a * b) = Φ^[k] a * Φ^[k] b := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, map_mul]

/-- The skew adjoint polynomial
$h^\dagger(x) = \sum_{j=0}^{\deg h} \Theta^j(h_{\deg h - j}) x^j$ in $S[x;\Theta]$
(Section 5, line 372). -/
noncomputable def skewDagger (Θ : S →+* S) (h : SkewPoly S Θ) : SkewPoly S Θ :=
  ∑ j ∈ Finset.range (h.natDegree + 1), monomial j (Θ^[j] (h.coeff (h.natDegree - j)))

/-- Definitional expansion of `skewDagger`. -/
theorem skewDagger_def (Θ : S →+* S) (h : SkewPoly S Θ) :
    skewDagger Θ h =
      ∑ j ∈ Finset.range (h.natDegree + 1), monomial j (Θ^[j] (h.coeff (h.natDegree - j))) :=
  rfl

/-- Coefficient `j` of `skewDagger Θ h`. -/
@[simp, grind =]
theorem coeff_skewDagger (Θ : S →+* S) (h : SkewPoly S Θ) (j : ℕ) :
    (skewDagger Θ h).coeff j =
      if j ≤ h.natDegree then Θ^[j] (h.coeff (h.natDegree - j)) else 0 := by
  rw [skewDagger_def, finsetSum_coeff]; simp_rw [coeff_monomial]
  split_ifs with hj
  · exact (Finset.sum_eq_single j (fun i _ hi ↦ by simp [hi])
      (fun hm ↦ absurd (Finset.mem_range.mpr (by omega)) hm)).trans (by simp)
  · exact Finset.sum_eq_zero fun i hi ↦ by
      have := Finset.mem_range.mp hi; simp [show i ≠ j by omega]

/-- The degree of `skewDagger Θ h` is at most `h.natDegree`. -/
theorem natDegree_skewDagger_le (Θ : S →+* S) (h : SkewPoly S Θ) :
    (skewDagger Θ h).natDegree ≤ h.natDegree := by
  refine natDegree_le_iff.mpr fun j hj ↦ ?_
  rw [coeff_skewDagger]; simp [show ¬ j ≤ h.natDegree by omega]

/-- When `Θ` is injective and `h.coeff 0 ≠ 0`, `skewDagger Θ h` has the exact same `natDegree` as
`h`. -/
theorem natDegree_skewDagger_of_coeff_zero_ne_zero {Θ : S →+* S} (hΘ : Function.Injective Θ)
    {h : SkewPoly S Θ} (hc0 : h.coeff 0 ≠ 0) :
    (skewDagger Θ h).natDegree = h.natDegree := by
  refine le_antisymm (natDegree_skewDagger_le Θ h) (le_natDegree_of_ne_zero ?_)
  rw [coeff_skewDagger, ite_eq_left_iff.mpr (fun hnot ↦ absurd le_rfl hnot), Nat.sub_self]
  intro hz
  exact hc0 ((hΘ.iterate h.natDegree).eq_iff.mp
    (hz.trans (ringHom_iterate_map_zero Θ h.natDegree).symm))

/-- When `Θ = RingHom.id S`, `skewDagger (RingHom.id S) h` reverses the coefficients of `h`. -/
theorem skewDagger_id_eq (h : SkewPoly S (RingHom.id S)) :
    skewDagger (RingHom.id S) h =
      ∑ j ∈ Finset.range (h.natDegree + 1), monomial j (h.coeff (h.natDegree - j)) := by
  rw [skewDagger_def]
  refine Finset.sum_congr rfl fun j _ ↦ by simp

end SkewDaggerDefs

section SkewDaggerDuality

private lemma coeff_X_pow_sub_one_local {S : Type*} [Ring S] (Θ : S →+* S) {n : ℕ} [NeZero n]
    (k : ℕ) :
    (X ^ n - 1 : SkewPoly S Θ).coeff k = if k = n then 1 else if k = 0 then -1 else 0 := by
  have hn0 : n ≠ 0 := NeZero.ne n
  rw [coeff_sub, X_pow_eq_monomial, coeff_monomial, ← C_one, coeff_C]
  rcases eq_or_ne k n with rfl | hkn
  · simp [hn0]
  · rcases eq_or_ne k 0 with rfl | hk0
    · simp [hn0, hn0.symm]
    · simp [hkn, Ne.symm hkn, hk0]

private lemma X_pow_sub_one_ne_zero_local {S : Type*} [Ring S] [Nontrivial S] (Θ : S →+* S)
    (n : ℕ) [NeZero n] : (X ^ n - 1 : SkewPoly S Θ) ≠ 0 := by
  intro h0
  have hc := congrArg (fun p : SkewPoly S Θ ↦ p.coeff n) h0
  rw [coeff_X_pow_sub_one_local, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), coeff_zero] at hc
  exact one_ne_zero hc

private lemma left_ne_zero_of_mul_eq_X_pow_sub_one {S : Type*} [Ring S] [Nontrivial S]
    {Φ : S →+* S} {n : ℕ} [NeZero n] {h g : SkewPoly S Φ} (hhg : h * g = X ^ n - 1) :
    h ≠ 0 :=
  fun h0 ↦ X_pow_sub_one_ne_zero_local Φ n (by rw [← hhg, h0, zero_mul])

private lemma right_ne_zero_of_mul_eq_X_pow_sub_one {S : Type*} [Ring S] [Nontrivial S]
    {Φ : S →+* S} {n : ℕ} [NeZero n] {h g : SkewPoly S Φ} (hhg : h * g = X ^ n - 1) :
    g ≠ 0 :=
  fun h0 ↦ X_pow_sub_one_ne_zero_local Φ n (by rw [← hhg, h0, mul_zero])

private lemma natDegree_X_pow_sub_one_local {S : Type*} [Ring S] [Nontrivial S] (Θ : S →+* S)
    (n : ℕ) [NeZero n] : (X ^ n - 1 : SkewPoly S Θ).natDegree = n := by
  refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
  · refine natDegree_le_iff.mpr fun k hk ↦ ?_
    rw [coeff_X_pow_sub_one_local]; simp [show k ≠ n by omega, show k ≠ 0 by omega]
  · rw [coeff_X_pow_sub_one_local, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    exact one_ne_zero

private lemma X_pow_sub_one_comm {S : Type*} [Ring S] (Φ : S →+* S) (n : ℕ)
    (hΦ : Φ^[n] = RingHom.id S) (p : SkewPoly S Φ) :
    (X ^ n - 1 : SkewPoly S Φ) * p = p * (X ^ n - 1 : SkewPoly S Φ) := by
  induction p using TauCeti.OreExtension.induction_on_mul with
  | C a =>
    rw [sub_mul, one_mul, mul_sub, mul_one, X_pow_mul_C_skew, congrFun hΦ a, RingHom.id_apply]
  | X => rw [sub_mul, one_mul, mul_sub, mul_one, ← pow_succ, ← pow_succ']
  | add p q ihp ihq => rw [mul_add, add_mul, ihp, ihq]
  | mul p q ihp ihq => rw [← mul_assoc, ihp, mul_assoc, ihq, ← mul_assoc]

private lemma mul_comm_of_mul_eq_X_pow_sub_one {F : Type*} [Field F] {Φ : F →+* F} {n : ℕ}
    [NeZero n] (hΦ : Φ^[n] = RingHom.id F) {h g : SkewPoly F Φ} (hhg : h * g = X ^ n - 1) :
    g * h = X ^ n - 1 := by
  have : IsDomain (SkewPoly F Φ) := TauCeti.OreExtension.isDomain Φ.injective
  have hh0 : h ≠ 0 := left_ne_zero_of_mul_eq_X_pow_sub_one hhg
  apply mul_left_cancel₀ hh0
  calc h * (g * h) = (h * g) * h := (mul_assoc h g h).symm
    _ = (X ^ n - 1) * h := by rw [hhg]
    _ = h * (X ^ n - 1) := X_pow_sub_one_comm Φ n hΦ h

private lemma mul_skewDagger_eq_X_pow_sub_one_aux {F : Type*} [Field F] (Φ : F →+* F) {n : ℕ}
    [NeZero n] {h g : SkewPoly F Φ} (hhg : h * g = X ^ n - 1) :
    (-∑ t ∈ Finset.range (g.natDegree + 1),
        monomial t (Φ^[n - g.natDegree + t] (g.coeff (g.natDegree - t)))) *
      skewDagger Φ h = X ^ n - 1 := by
  set d := h.natDegree
  set r := g.natDegree
  have hh0 : h ≠ 0 := left_ne_zero_of_mul_eq_X_pow_sub_one hhg
  have hg0 : g ≠ 0 := right_ne_zero_of_mul_eq_X_pow_sub_one hhg
  have hdr : d + r = n := by
    rw [← natDegree_mul (δ := 0) Φ.injective hh0 hg0, hhg, natDegree_X_pow_sub_one_local]
  let p : SkewPoly F Φ :=
    ∑ t ∈ Finset.range (r + 1), monomial t (Φ^[n - r + t] (g.coeff (r - t)))
  have hp_coeff : ∀ m : ℕ, p.coeff m =
      if m ≤ r then Φ^[n - r + m] (g.coeff (r - m)) else 0 := fun m ↦ by
    dsimp only [p]; rw [finsetSum_coeff]; simp_rw [coeff_monomial]
    split_ifs with hm
    · exact (Finset.sum_eq_single m (fun i _ hi ↦ by simp [hi])
        (fun hmem ↦ absurd (Finset.mem_range.mpr (by omega)) hmem)).trans (by simp)
    · exact Finset.sum_eq_zero fun i hi ↦ by
        have := Finset.mem_range.mp hi; simp [show i ≠ m by omega]
  suffices hneg : p * skewDagger Φ h = -(X ^ n - 1) by
    change (-p) * skewDagger Φ h = X ^ n - 1
    rw [neg_mul, hneg, neg_neg]
  apply OreExtension.ext; intro k
  rw [coeff_mul_right_eq_sum_deg_le Φ p (D := d) (natDegree_skewDagger_le Φ h) k, coeff_neg,
    coeff_X_pow_sub_one_local]
  by_cases hkn : k ≤ n
  · set m := n - k
    have hsum1 :
        (∑ j ∈ Finset.range (d + 1),
            if j ≤ k then p.coeff (k - j) * Φ^[k - j] ((skewDagger Φ h).coeff j) else 0) =
          ∑ i ∈ Finset.range (d + 1),
            if i ≤ m then Φ^[k] (h.coeff i * Φ^[i] (g.coeff (m - i))) else 0 := by
      rw [← Finset.sum_range_reflect
        (fun i ↦ if i ≤ m then Φ^[k] (h.coeff i * Φ^[i] (g.coeff (m - i))) else 0) (d + 1)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      set i := d + 1 - 1 - j
      have hi_def : i = d - j := rfl
      rw [coeff_skewDagger, ite_eq_left_iff.mpr (fun hnot ↦ absurd hjd hnot), hp_coeff]
      by_cases hjk : j ≤ k
      · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hjk hnot)]
        by_cases hkr : k - j ≤ r
        · have him : i ≤ m := by omega
          rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hkr hnot),
            ite_eq_left_iff.mpr (fun hnot ↦ absurd him hnot),
            show n - r + (k - j) = k + i by omega,
            show r - (k - j) = m - i by omega,
            show d - j = i from hi_def.symm,
            Function.iterate_add_apply,
            ← Function.iterate_add_apply Φ (k - j) j,
            show k - j + j = k by omega,
            mul_comm, ← ringHom_iterate_map_mul]
        · have him : ¬ i ≤ m := by omega
          rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hkr), zero_mul,
            ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 him)]
      · rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hjk)]
        by_cases him : i ≤ m
        · have hg_gt : r < m - i := by omega
          rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd him hnot),
            coeff_eq_zero_of_natDegree_lt hg_gt, ringHom_iterate_map_zero, mul_zero,
            ringHom_iterate_map_zero]
        · rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 him)]
    rw [hsum1]
    have hsub : Finset.range (d + 1) ⊆ Finset.range (max d m + 1) := Finset.range_mono (by omega)
    have hsub2 : Finset.range (m + 1) ⊆ Finset.range (max d m + 1) := Finset.range_mono (by omega)
    have hmax1 :
        (∑ i ∈ Finset.range (d + 1),
            if i ≤ m then Φ^[k] (h.coeff i * Φ^[i] (g.coeff (m - i))) else 0) =
          ∑ i ∈ Finset.range (max d m + 1),
            if i ≤ m then Φ^[k] (h.coeff i * Φ^[i] (g.coeff (m - i))) else 0 :=
      Finset.sum_subset hsub fun i _ hi ↦ by
        have hid : d < i := Nat.not_lt.mp (Finset.mem_range.not.mp hi)
        split_ifs
        · rw [coeff_eq_zero_of_natDegree_lt hid, zero_mul, ringHom_iterate_map_zero]
        · rfl
    have hmax2 :
        (∑ i ∈ Finset.range (max d m + 1),
            if i ≤ m then Φ^[k] (h.coeff i * Φ^[i] (g.coeff (m - i))) else 0) =
          ∑ i ∈ Finset.range (m + 1), Φ^[k] (h.coeff i * Φ^[i] (g.coeff (m - i))) := by
      rw [← Finset.sum_subset hsub2 fun i _ hi ↦ by
        have him : ¬ i ≤ m := by have := Finset.mem_range.not.mp hi; omega
        rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 him)]]
      exact Finset.sum_congr rfl fun i hi ↦ by
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd him hnot)]
    rw [hmax1, hmax2, ← ringHom_iterate_map_sum, ← coeff_mul_eq_sum_range, hhg,
      coeff_X_pow_sub_one_local]
    by_cases hk0 : k = 0
    · subst k
      have hm_eq : m = n := rfl
      rw [hm_eq]; simp [(NeZero.ne n).symm]
    · by_cases hkn_eq : k = n
      · subst k
        have hm_eq : m = 0 := Nat.sub_self n
        rw [hm_eq]; simp [(NeZero.ne n).symm]
      · have hm1 : m ≠ n := by dsimp [m]; omega
        have hm2 : m ≠ 0 := by dsimp [m]; omega
        simp [hk0, hkn_eq, hm1, hm2]
  · have hzero :
        (∑ j ∈ Finset.range (d + 1),
            if j ≤ k then p.coeff (k - j) * Φ^[k - j] ((skewDagger Φ h).coeff j) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      split_ifs with hjk
      · rw [hp_coeff, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (by omega)), zero_mul]
      · rfl
    rw [hzero]; simp [show k ≠ n by omega, show k ≠ 0 by omega]

/-- Explicit left cofactor for `skewDagger Θ.toRingHom h`: when `h * g = X ^ n - 1`, the polynomial
`gHat = -∑ t ∈ Finset.range (g.natDegree + 1),
  monomial t (Θ.toRingHom^[n - g.natDegree + t] (g.coeff (g.natDegree - t)))`
satisfies `gHat * skewDagger Θ.toRingHom h = X ^ n - 1`. -/
theorem mul_skewDagger_eq_X_pow_sub_one {F : Type*} [Field F] (Θ : F ≃+* F) {n : ℕ} [NeZero n]
    {h g : SkewPoly F Θ.toRingHom} (hhg : h * g = X ^ n - 1) :
    (-∑ t ∈ Finset.range (g.natDegree + 1),
        monomial t (Θ.toRingHom^[n - g.natDegree + t] (g.coeff (g.natDegree - t)))) *
      skewDagger Θ.toRingHom h = X ^ n - 1 :=
  mul_skewDagger_eq_X_pow_sub_one_aux Θ.toRingHom hhg

/-- Right-divisor witness for `skewDagger`: when `h * g = X ^ n - 1` over a field `F`,
`g.natDegree ≤ n` and `skewDagger Θ.toRingHom h` is a right divisor of `X ^ n - 1`
(Section 5, line 372). -/
theorem exists_mul_skewDagger_eq_X_pow_sub_one {F : Type*} [Field F] (Θ : F ≃+* F) {n : ℕ}
    [NeZero n] {h g : SkewPoly F Θ.toRingHom} (hhg : h * g = X ^ n - 1) :
    g.natDegree ≤ n ∧
      ∃ q : SkewPoly F Θ.toRingHom, q * skewDagger Θ.toRingHom h = X ^ n - 1 := by
  have hh0 : h ≠ 0 := left_ne_zero_of_mul_eq_X_pow_sub_one hhg
  have hg0 : g ≠ 0 := right_ne_zero_of_mul_eq_X_pow_sub_one hhg
  have hdeg : h.natDegree + g.natDegree = n := by
    rw [← natDegree_mul (δ := 0) Θ.toRingHom.injective hh0 hg0, hhg, natDegree_X_pow_sub_one_local]
  exact ⟨by omega, _, mul_skewDagger_eq_X_pow_sub_one Θ hhg⟩

private lemma natDegree_X_pow_mul_le {S : Type*} [Semiring S] (Φ : S →+* S) (s : ℕ)
    (g : SkewPoly S Φ) : ((X : SkewPoly S Φ) ^ s * g).natDegree ≤ s + g.natDegree := by
  rw [X_pow_eq_monomial]
  refine natDegree_le_iff.mpr fun k hk ↦ ?_
  rw [coeff_mul_eq_sum_range]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [coeff_monomial]
  split_ifs with his
  · subst his
    rw [coeff_eq_zero_of_natDegree_lt (by omega), ringHom_iterate_map_zero, mul_zero]
  · rw [zero_mul]

private lemma skewShift_skewPolyToWord_eq_mul_X {S : Type*} [Ring S] (Φ : S →+* S) {n : ℕ}
    [NeZero n] {p : SkewPoly S Φ} (hp : p.natDegree + 1 < n) :
    skewShift Φ n (skewPolyToWord Φ n p) = skewPolyToWord Φ n (X * p) := by
  have hp_lt : p.natDegree < n := by omega
  have hXp_deg : (X * p).natDegree < n := by
    have h1 : (X * p).natDegree ≤ 1 + p.natDegree := by
      simpa using natDegree_X_pow_mul_le Φ 1 p
    omega
  have hlast : (skewPolyToWord Φ n p) ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ = 0 := by
    change p.coeff (n - 1) = 0
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  apply wordToSkewPoly_injective Φ
  rw [wordToSkewPoly_skewShift, wordToSkewPoly_skewPolyToWord_of_natDegree_lt Φ hp_lt,
    wordToSkewPoly_skewPolyToWord_of_natDegree_lt Φ hXp_deg,
    hlast, map_zero, map_zero, zero_mul, sub_zero]

private lemma skewShift_iterate_skewPolyToWord_eq_X_pow_mul {S : Type*} [Ring S] (Φ : S →+* S)
    {n : ℕ} [NeZero n] {g : SkewPoly S Φ} {s : ℕ} (hs : s + g.natDegree < n) :
    (skewShift Φ n)^[s] (skewPolyToWord Φ n g) = skewPolyToWord Φ n (X ^ s * g) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hdeg := natDegree_X_pow_mul_le Φ s g
    rw [Function.iterate_succ_apply', ih (by omega),
      skewShift_skewPolyToWord_eq_mul_X Φ (by omega), ← mul_assoc, ← pow_succ']

private lemma dotProduct_X_pow_mul_skewDagger_eq_zero_aux {F : Type*} [Field F] (Φ : F →+* F)
    {n : ℕ} [NeZero n] (hΦ : Φ^[n] = RingHom.id F) {h g : SkewPoly F Φ}
    (hhg : h * g = X ^ n - 1) (hgdeg : 1 ≤ g.natDegree) {s : ℕ} (hs : s < n - g.natDegree) :
    skewPolyToWord Φ n (X ^ s * g) ⬝ᵥ skewPolyToWord Φ n (skewDagger Φ h) = 0 := by
  set d := h.natDegree
  have hh0 : h ≠ 0 := left_ne_zero_of_mul_eq_X_pow_sub_one hhg
  have hg0 : g ≠ 0 := right_ne_zero_of_mul_eq_X_pow_sub_one hhg
  have hdr : d + g.natDegree = n := by
    rw [← natDegree_mul (δ := 0) Φ.injective hh0 hg0, hhg, natDegree_X_pow_sub_one_local]
  have hgh : g * h = X ^ n - 1 := mul_comm_of_mul_eq_X_pow_sub_one hΦ hhg
  have hsd : s < d := by omega
  have hdn : d < n := by omega
  rw [dotProduct]
  refine (Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
    (X ^ s * g).coeff k * (skewDagger Φ h).coeff k) n).trans ?_
  have hsub : Finset.range (d + 1) ⊆ Finset.range n := Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub fun i _ hi ↦ by
    have hid : ¬ i ≤ d := by have := Finset.mem_range.not.mp hi; omega
    rw [coeff_skewDagger, ite_eq_right_iff.mpr fun hle ↦ absurd hle hid, mul_zero]]
  have hterm :
      (∑ i ∈ Finset.range (d + 1), (X ^ s * g).coeff i * (skewDagger Φ h).coeff i) =
        ∑ i ∈ Finset.range (d + 1),
          if s ≤ i then Φ^[s] (g.coeff (i - s) * Φ^[i - s] (h.coeff ((d - s) - (i - s))))
          else 0 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [coeff_skewDagger, ite_eq_left_iff.mpr (fun hnot ↦ absurd hid hnot),
      X_pow_eq_monomial, coeff_mul_eq_sum_range]
    by_cases hsi : s ≤ i
    · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hsi hnot)]
      have hsingle :
          (∑ j ∈ Finset.range (i + 1),
              (monomial s (1 : F) : SkewPoly F Φ).coeff j * Φ^[j] (g.coeff (i - j))) =
            Φ^[s] (g.coeff (i - s)) := by
        refine (Finset.sum_eq_single s (fun j _ hj ↦ by
          rw [coeff_monomial, ite_eq_right_iff.mpr (fun heq ↦ absurd heq.symm hj), zero_mul])
          (fun hm ↦ absurd (Finset.mem_range.mpr (by omega)) hm)).trans ?_
        rw [coeff_monomial, ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn), one_mul]
      have hiter_h :
          Φ^[i] (h.coeff (d - i)) = Φ^[s] (Φ^[i - s] (h.coeff ((d - s) - (i - s)))) := by
        rw [show d - i = (d - s) - (i - s) by omega,
          ← Function.iterate_add_apply Φ s (i - s), Nat.add_sub_of_le hsi]
      rw [hsingle, hiter_h, ← ringHom_iterate_map_mul]
    · rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hsi)]
      have hzero :
          (∑ j ∈ Finset.range (i + 1),
              (monomial s (1 : F) : SkewPoly F Φ).coeff j * Φ^[j] (g.coeff (i - j))) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [coeff_monomial, ite_eq_right_iff.mpr (fun heq ↦ by omega), zero_mul]
      rw [hzero, zero_mul]
  rw [hterm]
  have hsub_s : Finset.range s ⊆ Finset.range (d + 1) := Finset.range_mono (by omega)
  have hsplit :
      (∑ i ∈ Finset.range (d + 1),
          if s ≤ i then Φ^[s] (g.coeff (i - s) * Φ^[i - s] (h.coeff ((d - s) - (i - s))))
          else 0) =
        ∑ i ∈ Finset.range (d + 1) \ Finset.range s,
          Φ^[s] (g.coeff (i - s) * Φ^[i - s] (h.coeff ((d - s) - (i - s)))) := by
    rw [← Finset.sum_sdiff hsub_s]
    have hlow :
        (∑ i ∈ Finset.range s,
            if s ≤ i then Φ^[s] (g.coeff (i - s) * Φ^[i - s] (h.coeff ((d - s) - (i - s))))
            else 0) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have his : ¬ s ≤ i := by have := Finset.mem_range.mp hi; omega
        rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 his)]
    rw [hlow, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hsi : s ≤ i := Nat.not_lt.mp (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2)
    rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hsi hnot)]
  rw [hsplit]
  have hshift_sum :
      (∑ i ∈ Finset.range (d + 1) \ Finset.range s,
          Φ^[s] (g.coeff (i - s) * Φ^[i - s] (h.coeff ((d - s) - (i - s))))) =
        ∑ t ∈ Finset.range (d - s + 1), Φ^[s] (g.coeff t * Φ^[t] (h.coeff ((d - s) - t))) := by
    refine Finset.sum_nbij' (fun i ↦ i - s) (fun t ↦ t + s) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      have h1 := Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1
      rw [Finset.mem_range]; omega
    · intro t ht
      rw [Finset.mem_range] at ht
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range]; omega
    · intro i hi
      have h2 := Nat.not_lt.mp (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2)
      omega
    · intro t _; omega
    · intro _ _; rfl
  rw [hshift_sum, ← ringHom_iterate_map_sum, ← coeff_mul_eq_sum_range, hgh,
    coeff_X_pow_sub_one_local, ite_eq_right_iff.mpr (fun h ↦ by omega),
    ite_eq_right_iff.mpr (fun h ↦ by omega), ringHom_iterate_map_zero]

private lemma skewPolyToWord_mul_mem_of_iterates {F : Type*} [Field F] (Φ : F →+* F) {n : ℕ}
    [NeZero n] {g : SkewPoly F Φ} (hg : ∃ h : SkewPoly F Φ, h * g = X ^ n - 1)
    {C : LinearCode F (Fin n)} (hmem : ∀ s < n - g.natDegree,
      skewPolyToWord Φ n (X ^ s * g) ∈ C) :
    skewCyclicCodeOfGenPoly Φ n g ≤ C := by
  intro x hx
  obtain ⟨q, hq⟩ := (mem_skewCyclicCodeOfGenPoly_iff_exists_mul Φ hg x).mp hx
  by_cases hq0 : q = 0
  · have hx0 : x = 0 := wordToSkewPoly_injective Φ (by simp [hq, hq0])
    subst hx0; exact C.zero_mem
  · obtain ⟨h, hh⟩ := hg
    have hg0 : g ≠ 0 := right_ne_zero_of_mul_eq_X_pow_sub_one hh
    have hdeg_lt : (q * g).natDegree < n := by
      rw [← hq]; exact natDegree_wordToSkewPoly_lt Φ (NeZero.pos n) x
    rw [natDegree_mul (δ := 0) Φ.injective hq0 hg0] at hdeg_lt
    have hq_exp : q =
        ∑ s ∈ Finset.range (n - g.natDegree), OreExtension.C (q.coeff s) * X ^ s := by
      apply OreExtension.ext; intro k; rw [finsetSum_coeff]
      simp_rw [C_mul_X_pow_eq_monomial, coeff_monomial]
      by_cases hk : k < n - g.natDegree
      · exact ((Finset.sum_eq_single k (fun s _ hs ↦ by simp [hs])
          (fun hm ↦ absurd (Finset.mem_range.mpr hk) hm)).trans (by simp)).symm
      · rw [Finset.sum_eq_zero fun s hs ↦ by
          have := Finset.mem_range.mp hs; simp [show s ≠ k by omega]]
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    have hx_eq : x = ∑ s ∈ Finset.range (n - g.natDegree),
        q.coeff s • skewPolyToWord Φ n (X ^ s * g) := by
      apply wordToSkewPoly_injective Φ
      conv_lhs => rw [hq, hq_exp, Finset.sum_mul]
      change _ = (wordToSkewPolyLinearMap Φ n)
        (∑ s ∈ Finset.range (n - g.natDegree), q.coeff s • skewPolyToWord Φ n (X ^ s * g))
      rw [map_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have h1 := natDegree_X_pow_mul_le Φ s g
      have hs_lt := Finset.mem_range.mp hs
      rw [mul_assoc, map_smul]
      change _ = q.coeff s • wordToSkewPoly Φ (skewPolyToWord Φ n (X ^ s * g))
      rw [wordToSkewPoly_skewPolyToWord_of_natDegree_lt Φ (by omega)]
      apply OreExtension.ext; intro k; rw [coeff_smul, coeff_C_mul, smul_eq_mul]
    rw [hx_eq]
    exact C.sum_mem fun s hs ↦ C.smul_mem (q.coeff s) (hmem s (Finset.mem_range.mp hs))

private lemma isSkewCyclicCode_euclideanDual_of_iterate_eq_id {F : Type*} [Field F]
    {Φ : F →+* F} {n : ℕ} [NeZero n] (hΦ : Φ^[n] = RingHom.id F)
    {C : LinearCode F (Fin n)} (hC : IsSkewCyclicCode Φ C) :
    IsSkewCyclicCode Φ C.euclideanDual := by
  have hmix : IsMixedSkewCyclicCode Φ
      (mixedCodeProd C (⊥ : LinearCode (IdempRing F) (Fin 0))) :=
    isMixedSkewCyclicCode_mixedCodeProd_iff.mpr ⟨hC, fun y hy ↦ by
      rw [Submodule.mem_bot] at hy; subst hy; exact Subsingleton.elim _ _⟩
  have hdual := hmix.mixedDual_of_iterate_eq_id (NeZero.pos n) hΦ
  intro y hy
  have hy_mem : (y, (0 : Fin 0 → IdempRing F)) ∈
      mixedDual (mixedCodeProd C (⊥ : LinearCode (IdempRing F) (Fin 0))) := by
    rw [mixedDual_mixedCodeProd, mem_mixedCodeProd_iff]
    exact ⟨hy, Submodule.zero_mem _⟩
  have hshift := hdual (y, 0) hy_mem
  rw [mixedDual_mixedCodeProd, mem_mixedCodeProd_iff] at hshift
  exact hshift.1

/-- **Euclidean dual of a skew cyclic code** (Section 5, line 372): over a field `F` with
automorphism `Θ : F ≃+* F` (`n ≠ 0`) satisfying `Θ^[n] = id`, if `h * g = X ^ n - 1` in
`SkewPoly F Θ`, then `(skewCyclicCodeOfGenPoly Θ n g).euclideanDual =
skewCyclicCodeOfGenPoly Θ n (skewDagger Θ h)`. -/
theorem euclideanDual_skewCyclicCodeOfGenPoly {F : Type*} [Field F] (Θ : F ≃+* F) {n : ℕ}
    [NeZero n] (hΘ : Θ.toRingHom^[n] = RingHom.id F) {h g : SkewPoly F Θ.toRingHom}
    (hhg : h * g = X ^ n - 1) :
    (skewCyclicCodeOfGenPoly Θ.toRingHom n g).euclideanDual =
      skewCyclicCodeOfGenPoly Θ.toRingHom n (skewDagger Θ.toRingHom h) := by
  have hh0 : h ≠ 0 := left_ne_zero_of_mul_eq_X_pow_sub_one hhg
  have hg0 : g ≠ 0 := right_ne_zero_of_mul_eq_X_pow_sub_one hhg
  have hdr : h.natDegree + g.natDegree = n := by
    rw [← natDegree_mul (δ := 0) Θ.toRingHom.injective hh0 hg0, hhg, natDegree_X_pow_sub_one_local]
  obtain ⟨_, hdag_dvd⟩ := exists_mul_skewDagger_eq_X_pow_sub_one Θ hhg
  have hc0_prod : h.coeff 0 * g.coeff 0 = -1 := by
    have hz := congrArg (fun p : SkewPoly F Θ.toRingHom ↦ p.coeff 0) hhg
    rw [coeff_mul_eq_sum_range, Finset.range_one, Finset.sum_singleton,
      coeff_X_pow_sub_one_local] at hz
    simpa [(NeZero.ne n).symm] using hz
  have hhc0 : h.coeff 0 ≠ 0 := fun hz ↦ by
    rw [hz, zero_mul] at hc0_prod; exact one_ne_zero (neg_eq_zero.mp hc0_prod.symm)
  have hgc0 : g.coeff 0 ≠ 0 := fun hz ↦ by
    rw [hz, mul_zero] at hc0_prod; exact one_ne_zero (neg_eq_zero.mp hc0_prod.symm)
  have hdag_deg : (skewDagger Θ.toRingHom h).natDegree = h.natDegree :=
    natDegree_skewDagger_of_coeff_zero_ne_zero Θ.toRingHom.injective hhc0
  by_cases hgdeg0 : g.natDegree = 0
  · have htop : skewCyclicCodeOfGenPoly Θ.toRingHom n g = ⊤ := by
      rw [eq_top_iff]; intro c _
      rw [mem_skewCyclicCodeOfGenPoly_iff_exists_mul Θ.toRingHom ⟨h, hhg⟩]
      set c₀ := g.coeff 0
      have hgc0' : c₀ ≠ 0 := hgc0
      have hg_eq : g = C c₀ := by
        apply OreExtension.ext; intro k; cases k with
        | zero => rw [coeff_C]; simp [c₀]
        | succ k => rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_C]; simp
      refine ⟨wordToSkewPoly Θ.toRingHom c * C c₀⁻¹, ?_⟩
      conv_rhs => rw [mul_assoc, hg_eq]
      rw [← C_mul, inv_mul_cancel₀ hgc0', C_one, mul_one]
    rw [htop]
    have htop_dual : (⊤ : LinearCode F (Fin n)).euclideanDual = ⊥ := by
      ext x; simp only [Submodule.mem_euclideanDual, Submodule.mem_top, forall_true_left,
        Submodule.mem_bot]
      refine ⟨fun hx ↦ funext fun i ↦ ?_, fun h0 _ ↦ by simp [h0]⟩
      simpa using hx (Pi.single i 1)
    rw [htop_dual]; symm; apply Submodule.finrank_eq_zero.mp
    rw [finrank_skewCyclicCodeOfGenPoly Θ.toRingHom hdag_dvd, hdag_deg]; omega
  · have hgdeg1 : 1 ≤ g.natDegree := by omega
    have hmem_dual : skewPolyToWord Θ.toRingHom n (skewDagger Θ.toRingHom h) ∈
        (skewCyclicCodeOfGenPoly Θ.toRingHom n g).euclideanDual := by
      rw [Submodule.mem_euclideanDual]
      have hsub := skewPolyToWord_mul_mem_of_iterates Θ.toRingHom ⟨h, hhg⟩
        (C := (Submodule.span F
          {skewPolyToWord Θ.toRingHom n (skewDagger Θ.toRingHom h)}).euclideanDual)
        fun s hs ↦ by
          rw [Submodule.mem_euclideanDual]; intro y hy
          rw [Submodule.mem_span_singleton] at hy; obtain ⟨a, rfl⟩ := hy
          rw [smul_dotProduct, dotProduct_comm]
          have hdot := dotProduct_X_pow_mul_skewDagger_eq_zero_aux Θ.toRingHom hΘ hhg hgdeg1 hs
          change skewPolyToWord Θ.toRingHom n (X ^ s * g) ⬝ᵥ
            skewPolyToWord Θ.toRingHom n (skewDagger Θ.toRingHom h) = 0 at hdot
          rw [hdot, smul_zero]
      intro x hx
      have hx' := hsub hx
      rw [Submodule.mem_euclideanDual] at hx'
      rw [dotProduct_comm]
      exact hx' _ (Submodule.subset_span rfl)
    have hdual_sc : IsSkewCyclicCode Θ.toRingHom
        (skewCyclicCodeOfGenPoly Θ.toRingHom n g).euclideanDual :=
      isSkewCyclicCode_euclideanDual_of_iterate_eq_id hΘ
        (isSkewCyclicCode_skewCyclicCodeOfGenPoly Θ.toRingHom g)
    have hiter_dual : ∀ t : ℕ, (skewShift Θ.toRingHom n)^[t]
        (skewPolyToWord Θ.toRingHom n (skewDagger Θ.toRingHom h)) ∈
          (skewCyclicCodeOfGenPoly Θ.toRingHom n g).euclideanDual := fun t ↦ by
      induction t with
      | zero => exact hmem_dual
      | succ t ih => rw [Function.iterate_succ_apply']; exact hdual_sc _ ih
    have hle : skewCyclicCodeOfGenPoly Θ.toRingHom n (skewDagger Θ.toRingHom h) ≤
        (skewCyclicCodeOfGenPoly Θ.toRingHom n g).euclideanDual := by
      refine skewPolyToWord_mul_mem_of_iterates Θ.toRingHom hdag_dvd fun t ht ↦ ?_
      rw [← skewShift_iterate_skewPolyToWord_eq_X_pow_mul Θ.toRingHom (by omega)]
      exact hiter_dual t
    refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
    have hdim_sum := Submodule.finrank_add_finrank_euclideanDual
      (skewCyclicCodeOfGenPoly Θ.toRingHom n g)
    rw [Fintype.card_fin, finrank_skewCyclicCodeOfGenPoly Θ.toRingHom ⟨h, hhg⟩] at hdim_sum
    rw [finrank_skewCyclicCodeOfGenPoly Θ.toRingHom hdag_dvd, hdag_deg]
    omega

end SkewDaggerDuality

/-! ### 2. Polynomial embedding `toSkewPoly` and Lemma 4 (`\label{thm constadual}`, lines 373–377)
-/

section Lemma4CyclicDualContaining

/-- Coefficientwise embedding of an ordinary polynomial `f : S[X]` into `SkewPoly S Θ`. -/
noncomputable def toSkewPoly {S : Type*} [Semiring S] (Θ : S →+* S) (f : S[X]) : SkewPoly S Θ :=
  ∑ i ∈ Finset.range (f.natDegree + 1), monomial i (f.coeff i)

/-- Definitional expansion of `toSkewPoly`. -/
theorem toSkewPoly_def {S : Type*} [Semiring S] (Θ : S →+* S) (f : S[X]) :
    toSkewPoly Θ f = ∑ i ∈ Finset.range (f.natDegree + 1), monomial i (f.coeff i) := rfl

/-- Coefficient `i` of `toSkewPoly Θ f` equals `f.coeff i`. -/
@[simp, grind =]
theorem coeff_toSkewPoly {S : Type*} [Semiring S] (Θ : S →+* S) (f : S[X]) (i : ℕ) :
    (toSkewPoly Θ f).coeff i = f.coeff i := by
  rw [toSkewPoly_def, finsetSum_coeff]; simp_rw [coeff_monomial]
  by_cases hi : i ≤ f.natDegree
  · exact (Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj])
      (fun hm ↦ absurd (Finset.mem_range.mpr (by omega)) hm)).trans (by simp)
  · rw [Finset.sum_eq_zero fun j hj ↦ by
      have := Finset.mem_range.mp hj; simp [show j ≠ i by omega]]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- `toSkewPoly Θ f` has the same `natDegree` as `f`. -/
@[simp]
theorem natDegree_toSkewPoly {S : Type*} [Semiring S] (Θ : S →+* S) (f : S[X]) :
    (toSkewPoly Θ f).natDegree = f.natDegree := by
  refine le_antisymm ?_ ?_
  · refine natDegree_le_iff.mpr fun k hk ↦ ?_
    rw [coeff_toSkewPoly]; exact Polynomial.coeff_eq_zero_of_natDegree_lt hk
  · by_cases hf0 : f = 0
    · simp [hf0]
    · refine le_natDegree_of_ne_zero ?_
      rw [coeff_toSkewPoly]; exact Polynomial.leadingCoeff_ne_zero.mpr hf0

private lemma cyclicShift_iterate_polyToCodeword_eq_X_pow_mul {R : Type*} [CommRing R] {α : ℕ}
    [NeZero α] {f : R[X]} {m : ℕ} (hm : m + f.natDegree < α) :
    (cyclicShift R α)^[m] (polyToCodeword α f) = polyToCodeword α (Polynomial.X ^ m * f) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hdeg1 : (Polynomial.X ^ m * f).natDegree ≤ m + f.natDegree :=
      Polynomial.natDegree_mul_le.trans
        (Nat.add_le_add_right (Polynomial.natDegree_X_pow_le m) f.natDegree)
    have hdeg2 : (Polynomial.X ^ (m + 1) * f).natDegree ≤ m + 1 + f.natDegree :=
      Polynomial.natDegree_mul_le.trans
        (Nat.add_le_add_right (Polynomial.natDegree_X_pow_le (m + 1)) f.natDegree)
    have hlast : polyToCodeword α (Polynomial.X ^ m * f)
        ⟨α - 1, Nat.sub_lt (NeZero.pos α) Nat.one_pos⟩ = 0 := by
      rw [polyToCodeword_apply]
      change (Polynomial.X ^ m * f).coeff (α - 1) = 0
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [Function.iterate_succ_apply', ih (by omega)]
    apply codewordToPoly_injective
    rw [codewordToPoly_cyclicShift, codewordToPoly_polyToCodeword_of_natDegree_lt (by omega),
      codewordToPoly_polyToCodeword_of_natDegree_lt (by omega),
      hlast, map_zero, zero_mul, sub_zero, pow_succ', mul_assoc]

/-- When `Θ^[k] = RingHom.id F`, `Nat.Coprime α k`, `f ∣ Polynomial.X ^ α - 1`, and
`toSkewPoly Θ f` is a right divisor of `X ^ α - 1` in `SkewPoly F Θ`, the skew cyclic code
generated by `toSkewPoly Θ f` coincides with `TauCeti.cyclicCodeOfGenPoly α f`. -/
theorem skewCyclicCodeOfGenPoly_toSkewPoly_eq_cyclicCodeOfGenPoly {F : Type*} [Field F]
    (Θ : F →+* F) {k α : ℕ} [NeZero α] (hΘ : Θ^[k] = RingHom.id F) (hcop : Nat.Coprime α k)
    {f : F[X]} (hf : f ∣ Polynomial.X ^ α - 1)
    (hskew : ∃ h : SkewPoly F Θ, h * toSkewPoly Θ f = X ^ α - 1) :
    skewCyclicCodeOfGenPoly Θ α (toSkewPoly Θ f) = TauCeti.cyclicCodeOfGenPoly α f := by
  have hcyc : TauCeti.IsCyclicCode (skewCyclicCodeOfGenPoly Θ α (toSkewPoly Θ f)) :=
    (isSkewCyclicCode_skewCyclicCodeOfGenPoly Θ (toSkewPoly Θ f)).isCyclicCode_of_coprime hΘ hcop
  have hle : TauCeti.cyclicCodeOfGenPoly α f ≤ skewCyclicCodeOfGenPoly Θ α (toSkewPoly Θ f) := by
    intro v hv
    by_cases hv0 : v = 0
    · subst hv0; exact Submodule.zero_mem _
    · obtain ⟨q, hq⟩ := (TauCeti.mem_cyclicCodeOfGenPoly).mp hv
      have hf0 : f ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one hf
      have hcv0 : codewordToPoly v ≠ 0 := fun h0 ↦ hv0 (codewordToPoly_injective (by simp [h0]))
      have hq0 : q ≠ 0 := fun h0 ↦ hcv0 (by simp [hq, h0])
      have hdeg_lt : (f * q).natDegree < α := by
        rw [← hq]; exact natDegree_codewordToPoly_lt v
      rw [Polynomial.natDegree_mul hf0 hq0] at hdeg_lt
      have hw_mem : polyToCodeword α f ∈ skewCyclicCodeOfGenPoly Θ α (toSkewPoly Θ f) := by
        rw [mem_skewCyclicCodeOfGenPoly_iff]
        have hws : wordToSkewPoly Θ (polyToCodeword α f) = toSkewPoly Θ f := by
          apply OreExtension.ext; intro i
          rw [coeff_wordToSkewPoly_eq_ite, coeff_toSkewPoly]
          split_ifs with hi
          · rfl
          · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
        rw [hws]; exact Submodule.subset_span rfl
      have hiter_mem : ∀ m : ℕ,
          (cyclicShift F α)^[m] (polyToCodeword α f) ∈
            skewCyclicCodeOfGenPoly Θ α (toSkewPoly Θ f) := fun m ↦ by
        induction m with
        | zero => exact hw_mem
        | succ m ih => rw [Function.iterate_succ_apply']; exact hcyc _ ih
      have hv_eq : v = ∑ m ∈ Finset.range (q.natDegree + 1),
          q.coeff m • (cyclicShift F α)^[m] (polyToCodeword α f) := by
        apply codewordToPoly_injective
        conv_lhs => rw [hq, q.as_sum_range, Finset.mul_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmq : m ≤ q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hdeg_m : (Polynomial.X ^ m * f).natDegree ≤ m + f.natDegree :=
          Polynomial.natDegree_mul_le.trans
            (Nat.add_le_add_right (Polynomial.natDegree_X_pow_le m) f.natDegree)
        rw [cyclicShift_iterate_polyToCodeword_eq_X_pow_mul (by omega), map_smul,
          codewordToPoly_polyToCodeword_of_natDegree_lt (by omega),
          ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.smul_eq_C_mul]
        ring
      rw [hv_eq]
      exact Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (hiter_mem m)
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [finrank_skewCyclicCodeOfGenPoly Θ hskew, natDegree_toSkewPoly,
    TauCeti.finrank_cyclicCodeOfGenPoly hf]

/-- **Lemma 4** (Section 5, `\label{thm constadual}`, lines 373–377): for a cyclic code
`TauCeti.cyclicCodeOfGenPoly α f` of length `α ≠ 0` over a field `F` with `f ∣ X ^ α - 1`,
`(TauCeti.cyclicCodeOfGenPoly α f).euclideanDual ≤ TauCeti.cyclicCodeOfGenPoly α f` if and only
if `f * f.reverse ∣ X ^ α - 1`. -/
theorem cyclicCodeOfGenPoly_dual_le_iff {F : Type*} [Field F] {α : ℕ} [NeZero α] {f : F[X]}
    (hf : f ∣ Polynomial.X ^ α - 1) :
    (TauCeti.cyclicCodeOfGenPoly α f).euclideanDual ≤ TauCeti.cyclicCodeOfGenPoly α f ↔
      f * f.reverse ∣ Polynomial.X ^ α - 1 := by
  have hf0 : f ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one hf
  set h : F[X] := (Polynomial.X ^ α - 1) / f
  have hhf : h * f = Polynomial.X ^ α - 1 := by
    rw [mul_comm]; exact EuclideanDomain.mul_div_cancel' hf0 hf
  have hh_dvd : h ∣ Polynomial.X ^ α - 1 := ⟨f, by rw [← hhf, mul_comm]⟩
  have hrev_dvd : h.reverse ∣ Polynomial.X ^ α - 1 := TauCeti.reverse_dvd_X_pow_sub_one hhf
  rw [TauCeti.euclideanDual_cyclicCodeOfGenPoly_of_mul_eq hhf]
  constructor
  · intro hle
    by_cases hdeg : h.reverse.natDegree = α
    · have hXn0 : (Polynomial.X ^ α - 1 : F[X]) ≠ 0 :=
        Polynomial.X_pow_sub_C_ne_zero (NeZero.pos α) 1
      have hh0 : h ≠ 0 := fun h0 ↦ hXn0 (by rw [h0, zero_mul] at hhf; exact hhf.symm)
      have hsum : h.natDegree + f.natDegree = α := by
        rw [← Polynomial.natDegree_mul hh0 hf0, hhf, ← Polynomial.C_1,
          Polynomial.natDegree_X_pow_sub_C]
      have hrev_deg := TauCeti.natDegree_reverse_of_dvd_X_pow_sub_one (n := α) hh_dvd
      have hfdeg0 : f.natDegree = 0 := by omega
      have hfc0 : f.coeff 0 ≠ 0 := fun hz ↦
        hf0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hfdeg0, hz, map_zero])
      have hcu : IsUnit (Polynomial.C (f.coeff 0)) := IsUnit.map Polynomial.C hfc0.isUnit
      have hfu : IsUnit f := by rwa [Polynomial.eq_C_of_natDegree_eq_zero hfdeg0]
      have hfrev_u : IsUnit f.reverse := by
        rwa [Polynomial.eq_C_of_natDegree_eq_zero hfdeg0, Polynomial.reverse_C]
      exact (hfu.mul hfrev_u).dvd
    · have hdeg_lt : h.reverse.natDegree < α :=
        lt_of_le_of_ne (TauCeti.natDegree_le_of_dvd_X_pow_sub_one hrev_dvd) hdeg
      have hmem : polyToCodeword α h.reverse ∈ TauCeti.cyclicCodeOfGenPoly α h.reverse :=
        TauCeti.polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt
          ((Polynomial.natDegree_lt_iff_degree_lt
            (TauCeti.ne_zero_of_dvd_X_pow_sub_one hrev_dvd)).mp hdeg_lt) dvd_rfl
      have hdvd : f ∣ h.reverse := by
        have hmem' := TauCeti.mem_cyclicCodeOfGenPoly.mp (hle hmem)
        rwa [codewordToPoly_polyToCodeword_of_natDegree_lt hdeg_lt] at hmem'
      obtain ⟨q, hq⟩ := hdvd
      have hh_rev_rev : h.reverse.reverse = h := by
        ext i
        rw [Polynomial.coeff_reverse, Polynomial.coeff_reverse,
          TauCeti.natDegree_reverse_of_dvd_X_pow_sub_one (n := α) hh_dvd,
          Polynomial.revAt_invol]
      have hh_eq : h = f.reverse * q.reverse := by
        rw [← hh_rev_rev, hq, Polynomial.reverse_mul_of_domain]
      exact ⟨q.reverse, by rw [← hhf, hh_eq]; ring⟩
  · rintro ⟨q, hq⟩
    have hfrev_dvd : f.reverse ∣ Polynomial.X ^ α - 1 :=
      dvd_trans (dvd_mul_left f.reverse f) ⟨q, by rw [hq]⟩
    have hfrev_rev : f.reverse.reverse = f := by
      ext i
      rw [Polynomial.coeff_reverse, Polynomial.coeff_reverse,
        TauCeti.natDegree_reverse_of_dvd_X_pow_sub_one (n := α) hf, Polynomial.revAt_invol]
    have hh_eq : h = q * f.reverse :=
      mul_right_cancel₀ hf0 (by rw [hhf, hq]; ring)
    refine TauCeti.cyclicCodeOfGenPoly_antitone ⟨q.reverse, ?_⟩
    rw [hh_eq, Polynomial.reverse_mul_of_domain, hfrev_rev, mul_comm]

/-- **Lemma 4** (Section 5, `\label{thm constadual}`, skew-generator form): when
`Θ^[k] = RingHom.id F`, `Nat.Coprime α k`, `f ∣ Polynomial.X ^ α - 1`, and `toSkewPoly Θ f`
right-divides `X ^ α - 1`, `(skewCyclicCodeOfGenPoly Θ α (toSkewPoly Θ f)).euclideanDual ≤
skewCyclicCodeOfGenPoly Θ α (toSkewPoly Θ f)` iff `f * f.reverse ∣ Polynomial.X ^ α - 1`. -/
theorem skewCyclicCodeOfGenPoly_toSkewPoly_dual_le_iff {F : Type*} [Field F] (Θ : F →+* F)
    {k α : ℕ} [NeZero α] (hΘ : Θ^[k] = RingHom.id F) (hcop : Nat.Coprime α k)
    {f : F[X]} (hf : f ∣ Polynomial.X ^ α - 1)
    (hskew : ∃ h : SkewPoly F Θ, h * toSkewPoly Θ f = X ^ α - 1) :
    (skewCyclicCodeOfGenPoly Θ α (toSkewPoly Θ f)).euclideanDual ≤
      skewCyclicCodeOfGenPoly Θ α (toSkewPoly Θ f) ↔
      f * f.reverse ∣ Polynomial.X ^ α - 1 := by
  rw [skewCyclicCodeOfGenPoly_toSkewPoly_eq_cyclicCodeOfGenPoly Θ hΘ hcop hf hskew,
    cyclicCodeOfGenPoly_dual_le_iff hf]

end Lemma4CyclicDualContaining

/-! ### 3. Lemma 5 (`\label{lemm dualcyc}`, lines 379–381) -/

section Lemma5SkewDualContaining

/-- Containment of skew cyclic codes generated by right divisors `g, d` of `X ^ n - 1` holds if
and only if `g` right-divides `d`. -/
theorem skewCyclicCodeOfGenPoly_le_iff_exists_mul {F : Type*} [Field F] (Φ : F →+* F) {n : ℕ}
    [NeZero n] {g d : SkewPoly F Φ} (hg : ∃ h : SkewPoly F Φ, h * g = X ^ n - 1)
    (hd : ∃ u : SkewPoly F Φ, u * d = X ^ n - 1) :
    skewCyclicCodeOfGenPoly Φ n d ≤ skewCyclicCodeOfGenPoly Φ n g ↔
      ∃ q : SkewPoly F Φ, q * g = d := by
  constructor
  · intro hle
    obtain ⟨h, hhg⟩ := hg
    obtain ⟨u, hud⟩ := hd
    have hu0 : u ≠ 0 := left_ne_zero_of_mul_eq_X_pow_sub_one hud
    have hd0 : d ≠ 0 := right_ne_zero_of_mul_eq_X_pow_sub_one hud
    have hudeg : u.natDegree + d.natDegree = n := by
      rw [← natDegree_mul (δ := 0) Φ.injective hu0 hd0, hud, natDegree_X_pow_sub_one_local]
    by_cases hdn : d.natDegree = n
    · have hu_deg0 : u.natDegree = 0 := by omega
      have hu_eq : u = C (u.coeff 0) := by
        apply OreExtension.ext; intro k; cases k with
        | zero => rw [coeff_C]; simp
        | succ k => rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_C]; simp
      have huc0 : u.coeff 0 ≠ 0 := fun hz ↦ hu0 (by
        rw [hu_eq, hz, map_zero])
      refine ⟨C (u.coeff 0)⁻¹ * h, ?_⟩
      calc (C (u.coeff 0)⁻¹ * h) * g
          = C (u.coeff 0)⁻¹ * (h * g) := mul_assoc _ _ _
        _ = C (u.coeff 0)⁻¹ * (u * d) := by rw [hhg, hud]
        _ = (C (u.coeff 0)⁻¹ * C (u.coeff 0)) * d := by rw [← mul_assoc, ← hu_eq]
        _ = d := by rw [← C_mul, inv_mul_cancel₀ huc0, C_one, one_mul]
    · have hd_lt : d.natDegree < n := by omega
      have hw_mem : skewPolyToWord Φ n d ∈ skewCyclicCodeOfGenPoly Φ n d := by
        rw [mem_skewCyclicCodeOfGenPoly_iff,
          wordToSkewPoly_skewPolyToWord_of_natDegree_lt Φ hd_lt]
        exact Submodule.subset_span rfl
      obtain ⟨q, hq⟩ := (mem_skewCyclicCodeOfGenPoly_iff_exists_mul Φ ⟨h, hhg⟩ _).mp (hle hw_mem)
      rw [wordToSkewPoly_skewPolyToWord_of_natDegree_lt Φ hd_lt] at hq
      exact ⟨q, hq.symm⟩
  · rintro ⟨q, rfl⟩ c hc
    obtain ⟨u, r, hur⟩ := (mem_skewCyclicCodeOfGenPoly_iff_exists_mul_add Φ (q * g) c).mp hc
    exact (mem_skewCyclicCodeOfGenPoly_iff_exists_mul_add Φ g c).mpr
      ⟨u * q, r, by rw [mul_assoc, hur]⟩

/-- **Lemma 5** (Section 5, `\label{lemm dualcyc}`, lines 379–381): for a skew cyclic code of
length `α ≠ 0` over a field `F` with `Θ : F ≃+* F`, `Θ.toRingHom^[α] = RingHom.id F`, and
`h * g = X ^ α - 1`, `(skewCyclicCodeOfGenPoly Θ.toRingHom α g).euclideanDual ≤
skewCyclicCodeOfGenPoly Θ.toRingHom α g` if and only if `X ^ α - 1` right-divides
`skewDagger Θ.toRingHom h * h`. -/
theorem skewCyclicCodeOfGenPoly_dual_le_iff {F : Type*} [Field F] (Θ : F ≃+* F) {α : ℕ}
    [NeZero α] (hΘ : Θ.toRingHom^[α] = RingHom.id F) {h g : SkewPoly F Θ.toRingHom}
    (hhg : h * g = X ^ α - 1) :
    (skewCyclicCodeOfGenPoly Θ.toRingHom α g).euclideanDual ≤
      skewCyclicCodeOfGenPoly Θ.toRingHom α g ↔
      ∃ q : SkewPoly F Θ.toRingHom, q * (X ^ α - 1) = skewDagger Θ.toRingHom h * h := by
  have hh0 : h ≠ 0 := left_ne_zero_of_mul_eq_X_pow_sub_one hhg
  have : IsDomain (SkewPoly F Θ.toRingHom) :=
    TauCeti.OreExtension.isDomain Θ.toRingHom.injective
  have hgh : g * h = X ^ α - 1 := mul_comm_of_mul_eq_X_pow_sub_one hΘ hhg
  obtain ⟨_, hdag_dvd⟩ := exists_mul_skewDagger_eq_X_pow_sub_one Θ hhg
  rw [euclideanDual_skewCyclicCodeOfGenPoly Θ hΘ hhg,
    skewCyclicCodeOfGenPoly_le_iff_exists_mul Θ.toRingHom ⟨h, hhg⟩ hdag_dvd]
  refine exists_congr fun q ↦ ?_
  rw [← hgh, ← mul_assoc, mul_left_inj' hh0]

end Lemma5SkewDualContaining

/-! ### 4. Theorem 5.1 (`\label{dualcon}`, lines 383–390) -/

section Theorem11MixedDualContaining

/-- **Theorem 5.1** (Section 5, `\label{dualcon}`, lines 383–390): a separable
$\mathbb{F}_q\mathcal{R}$-skew cyclic code `C = mixedCodeProd (skewCyclicCodeOfGenPoly Θ α f)
(ringCodeFromComps (skewCyclicCodeOfGenPoly Θ β g₁) (skewCyclicCodeOfGenPoly Θ β g₂))` with
`h * f = X ^ α - 1`, `h₁ * g₁ = X ^ β - 1`, `h₂ * g₂ = X ^ β - 1`, `Θ^[α] = id`, and `Θ^[β] = id`
is dual-containing (`mixedDual C ≤ C`) if and only if `X ^ α - 1` right-divides `h^\dagger * h`
and `X ^ β - 1` right-divides `hᵢ^\dagger * hᵢ` for `i = 1, 2`. -/
theorem mixedDual_le_skewCyclicProd_iff {F : Type*} [Field F] (Θ : F ≃+* F) {α β : ℕ}
    [NeZero α] [NeZero β] (hΘα : Θ.toRingHom^[α] = RingHom.id F)
    (hΘβ : Θ.toRingHom^[β] = RingHom.id F)
    {h f g₁ g₂ h₁ h₂ : SkewPoly F Θ.toRingHom}
    (hhf : h * f = X ^ α - 1) (hh₁g₁ : h₁ * g₁ = X ^ β - 1) (hh₂g₂ : h₂ * g₂ = X ^ β - 1) :
    let C := mixedCodeProd (skewCyclicCodeOfGenPoly Θ.toRingHom α f)
      (ringCodeFromComps (skewCyclicCodeOfGenPoly Θ.toRingHom β g₁)
        (skewCyclicCodeOfGenPoly Θ.toRingHom β g₂))
    mixedDual C ≤ C ↔
      (∃ q : SkewPoly F Θ.toRingHom, q * (X ^ α - 1) = skewDagger Θ.toRingHom h * h) ∧
      (∃ q₁ : SkewPoly F Θ.toRingHom, q₁ * (X ^ β - 1) = skewDagger Θ.toRingHom h₁ * h₁) ∧
      (∃ q₂ : SkewPoly F Θ.toRingHom, q₂ * (X ^ β - 1) = skewDagger Θ.toRingHom h₂ * h₂) := by
  dsimp only
  rw [← mixedDual_le_mixedCodeProd_iff, euclideanDual_ringCodeFromComps,
    ringCodeFromComps_le_ringCodeFromComps_iff,
    skewCyclicCodeOfGenPoly_dual_le_iff Θ hΘα hhf,
    skewCyclicCodeOfGenPoly_dual_le_iff Θ hΘβ hh₁g₁,
    skewCyclicCodeOfGenPoly_dual_le_iff Θ hΘβ hh₂g₂]

/-- Equality-hypothesis formulation of **Theorem 5.1** (`\label{dualcon}`). -/
theorem mixedDual_le_iff_of_eq_skewCyclicProd {F : Type*} [Field F] (Θ : F ≃+* F) {α β : ℕ}
    [NeZero α] [NeZero β] (hΘα : Θ.toRingHom^[α] = RingHom.id F)
    (hΘβ : Θ.toRingHom^[β] = RingHom.id F) {C : MixedLinearCode F α β}
    {h f g₁ g₂ h₁ h₂ : SkewPoly F Θ.toRingHom}
    (hC : C = mixedCodeProd (skewCyclicCodeOfGenPoly Θ.toRingHom α f)
      (ringCodeFromComps (skewCyclicCodeOfGenPoly Θ.toRingHom β g₁)
        (skewCyclicCodeOfGenPoly Θ.toRingHom β g₂)))
    (hhf : h * f = X ^ α - 1) (hh₁g₁ : h₁ * g₁ = X ^ β - 1) (hh₂g₂ : h₂ * g₂ = X ^ β - 1) :
    mixedDual C ≤ C ↔
      (∃ q : SkewPoly F Θ.toRingHom, q * (X ^ α - 1) = skewDagger Θ.toRingHom h * h) ∧
      (∃ q₁ : SkewPoly F Θ.toRingHom, q₁ * (X ^ β - 1) = skewDagger Θ.toRingHom h₁ * h₁) ∧
      (∃ q₂ : SkewPoly F Θ.toRingHom, q₂ * (X ^ β - 1) = skewDagger Θ.toRingHom h₂ * h₂) := by
  rw [hC]; exact mixedDual_le_skewCyclicProd_iff Θ hΘα hΘβ hhf hh₁g₁ hh₂g₂

end Theorem11MixedDualContaining

/-! ### 5. Theorem 5.2 (`\label{thquantum}`), Corollary 2 (`\label{coro-quantum}`), and boundary
witness -/

section QuantumCodeTheorems

/-- Conclusion predicate for Theorem 5.2 (`\label{thquantum}`) and Corollary 2
(`\label{coro-quantum}`): the Gray image `φC = mixedGrayCode M C` yields a CSS quantum code
`[[α + 2 * β, 2 * finrank F φC - (α + 2 * β), cssMinDist φC φC]]_q` whose distance satisfies
`hammingMinDist ≤ cssMinDist` whenever `α + 2 * β < 2 * finrank F φC`. -/
def HasMixedGrayCSSCode {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod p) F] [Fintype I] [DecidableEq I]
    (α_b β_b : Module.Basis I (ZMod p) F) {α β : ℕ}
    (M : Matrix (Fin 2) (Fin 2) F) (C : MixedLinearCode F α β) : Prop :=
  let φC := mixedGrayCode M C
  (∃ Q : Submodule ℂ (EuclideanSpace ℂ (Fin (α + 2 * β) → I → ZMod p)),
    HasQuantumParameters Q α_b β_b (2 * Module.finrank F φC - (α + 2 * β))
      (cssMinDist φC φC)) ∧
    (α + 2 * β < 2 * Module.finrank F φC →
      (φC : Set (Fin (α + 2 * β) → F)).hammingMinDist ≤ cssMinDist φC φC)

/-- Definitional characterization of `HasMixedGrayCSSCode`. -/
@[simp]
theorem hasMixedGrayCSSCode_iff {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod p) F] [Fintype I] [DecidableEq I]
    (α_b β_b : Module.Basis I (ZMod p) F) {α β : ℕ}
    (M : Matrix (Fin 2) (Fin 2) F) (C : MixedLinearCode F α β) :
    HasMixedGrayCSSCode α_b β_b M C ↔
      let φC := mixedGrayCode M C
      (∃ Q : Submodule ℂ (EuclideanSpace ℂ (Fin (α + 2 * β) → I → ZMod p)),
        HasQuantumParameters Q α_b β_b (2 * Module.finrank F φC - (α + 2 * β))
          (cssMinDist φC φC)) ∧
        (α + 2 * β < 2 * Module.finrank F φC →
          (φC : Set (Fin (α + 2 * β) → F)).hammingMinDist ≤ cssMinDist φC φC) :=
  Iff.rfl

private lemma quantum_code_of_separable_dual {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F]
    [Fintype F] [DecidableEq F] [Algebra (ZMod p) F] [Fintype I] [DecidableEq I]
    {α_b β_b : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α_b β_b)
    {α β : ℕ} {M : Matrix (Fin 2) (Fin 2) F} {γ : F} (hγ : γ ≠ 0)
    (hM : M * Mᵀ = γ • (1 : Matrix (Fin 2) (Fin 2) F))
    {C' : LinearCode F (Fin α)} {D : LinearCode (IdempRing F) (Fin β)}
    (hC' : C'.euclideanDual ≤ C') (hD : D.euclideanDual ≤ D) :
    HasMixedGrayCSSCode α_b β_b M (mixedCodeProd C' D) := by
  have hC_dual : mixedDual (mixedCodeProd C' D) ≤ mixedCodeProd C' D :=
    (mixedDual_le_mixedCodeProd_iff C' D).mp ⟨hC', hD⟩
  have hCSS : (mixedGrayCode M (mixedCodeProd C' D)).euclideanDual ≤
      mixedGrayCode M (mixedCodeProd C' D) :=
    (isMixedDualContaining_iff_euclideanDual_le_mixedGrayCode hγ hM
      (isSeparableMixedCode_mixedCodeProd C' D)).mp hC_dual
  exact ⟨css_code_existence_self hαβ hCSS, fun hlt ↦ le_cssMinDist_self_of_lt hCSS hlt⟩

/-- **Theorem 5.2** (Section 5, `\label{thquantum}`, lines 392–398): for a separable
$\mathbb{F}_q\mathcal{R}$-skew cyclic code `C` satisfying the right-divisibility conditions of
Theorem 5.1 and a Gray-map matrix `M` with `M * Mᵀ = γ • 1` (`γ ≠ 0`), `mixedGrayCode M C` is
dual-containing and yields a CSS quantum code
`[[α + 2 * β, 2 * finrank F (mixedGrayCode M C) - (α + 2 * β), d]]_q`, where
`d = cssMinDist (mixedGrayCode M C) (mixedGrayCode M C)` satisfies `hammingMinDist ≤ d` whenever
`α + 2 * β < 2 * finrank F (mixedGrayCode M C)`. -/
theorem quantum_code_of_skew_rightDvd {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod p) F] [Fintype I] [DecidableEq I]
    {α_b β_b : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α_b β_b)
    (Θ : F ≃+* F) {α β : ℕ} [NeZero α] [NeZero β]
    (hΘα : Θ.toRingHom^[α] = RingHom.id F) (hΘβ : Θ.toRingHom^[β] = RingHom.id F)
    {M : Matrix (Fin 2) (Fin 2) F} {γ : F} (hγ : γ ≠ 0)
    (hM : M * Mᵀ = γ • (1 : Matrix (Fin 2) (Fin 2) F))
    {h f g₁ g₂ h₁ h₂ : SkewPoly F Θ.toRingHom}
    (hhf : h * f = X ^ α - 1) (hh₁g₁ : h₁ * g₁ = X ^ β - 1) (hh₂g₂ : h₂ * g₂ = X ^ β - 1)
    (hdvd : ∃ q : SkewPoly F Θ.toRingHom, q * (X ^ α - 1) = skewDagger Θ.toRingHom h * h)
    (hdvd₁ : ∃ q₁ : SkewPoly F Θ.toRingHom, q₁ * (X ^ β - 1) = skewDagger Θ.toRingHom h₁ * h₁)
    (hdvd₂ : ∃ q₂ : SkewPoly F Θ.toRingHom, q₂ * (X ^ β - 1) = skewDagger Θ.toRingHom h₂ * h₂) :
    let C := mixedCodeProd (skewCyclicCodeOfGenPoly Θ.toRingHom α f)
      (ringCodeFromComps (skewCyclicCodeOfGenPoly Θ.toRingHom β g₁)
        (skewCyclicCodeOfGenPoly Θ.toRingHom β g₂))
    HasMixedGrayCSSCode α_b β_b M C := by
  dsimp only
  refine quantum_code_of_separable_dual hαβ hγ hM
    ((skewCyclicCodeOfGenPoly_dual_le_iff Θ hΘα hhf).mpr hdvd) ?_
  rw [euclideanDual_ringCodeFromComps, ringCodeFromComps_le_ringCodeFromComps_iff,
    skewCyclicCodeOfGenPoly_dual_le_iff Θ hΘβ hh₁g₁,
    skewCyclicCodeOfGenPoly_dual_le_iff Θ hΘβ hh₂g₂]
  exact ⟨hdvd₁, hdvd₂⟩

/-- **Corollary 2** (Section 5, `\label{coro-quantum}`, cyclic $\mathcal{C}'$ form): when
$\mathcal{C}' = \langle f(x) \rangle$ is a cyclic code with $f(x) f^*(x) \mid x^\alpha - 1$ and
$\mathscr{C}$ satisfies the right-divisibility conditions of Theorem 5.1, `mixedGrayCode M C`
yields a CSS quantum code `[[α + 2 * β, 2 * finrank F (mixedGrayCode M C) - (α + 2 * β), d]]_q`
with `hammingMinDist ≤ d` whenever `α + 2 * β < 2 * finrank F (mixedGrayCode M C)`. -/
theorem quantum_code_of_cyclic_and_skew_rightDvd {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F]
    [Fintype F] [DecidableEq F] [Algebra (ZMod p) F] [Fintype I] [DecidableEq I]
    {α_b β_b : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α_b β_b)
    (Θ : F ≃+* F) {α β : ℕ} [NeZero α] [NeZero β] (hΘβ : Θ.toRingHom^[β] = RingHom.id F)
    {M : Matrix (Fin 2) (Fin 2) F} {γ : F} (hγ : γ ≠ 0)
    (hM : M * Mᵀ = γ • (1 : Matrix (Fin 2) (Fin 2) F))
    {f : F[X]} (hf : f ∣ Polynomial.X ^ α - 1) (hfrev : f * f.reverse ∣ Polynomial.X ^ α - 1)
    {g₁ g₂ h₁ h₂ : SkewPoly F Θ.toRingHom}
    (hh₁g₁ : h₁ * g₁ = X ^ β - 1) (hh₂g₂ : h₂ * g₂ = X ^ β - 1)
    (hdvd₁ : ∃ q₁ : SkewPoly F Θ.toRingHom, q₁ * (X ^ β - 1) = skewDagger Θ.toRingHom h₁ * h₁)
    (hdvd₂ : ∃ q₂ : SkewPoly F Θ.toRingHom, q₂ * (X ^ β - 1) = skewDagger Θ.toRingHom h₂ * h₂) :
    let C := mixedCodeProd (TauCeti.cyclicCodeOfGenPoly α f)
      (ringCodeFromComps (skewCyclicCodeOfGenPoly Θ.toRingHom β g₁)
        (skewCyclicCodeOfGenPoly Θ.toRingHom β g₂))
    HasMixedGrayCSSCode α_b β_b M C := by
  dsimp only
  refine quantum_code_of_separable_dual hαβ hγ hM
    ((cyclicCodeOfGenPoly_dual_le_iff hf).mpr hfrev) ?_
  rw [euclideanDual_ringCodeFromComps, ringCodeFromComps_le_ringCodeFromComps_iff,
    skewCyclicCodeOfGenPoly_dual_le_iff Θ hΘβ hh₁g₁,
    skewCyclicCodeOfGenPoly_dual_le_iff Θ hΘβ hh₂g₂]
  exact ⟨hdvd₁, hdvd₂⟩

/-- **Corollary 2** (Section 5, `\label{coro-quantum}`, coprime skew-generator form): when
`Θ.toRingHom^[k] = RingHom.id F`, `Nat.Coprime α k`, `f ∣ Polynomial.X ^ α - 1`,
`toSkewPoly Θ.toRingHom f` right-divides `X ^ α - 1`, `f * f.reverse ∣ Polynomial.X ^ α - 1`, and
`mathscrC` satisfies the right-divisibility conditions of Theorem 5.1, `mixedGrayCode M C` yields
a CSS quantum code `[[α + 2 * β, 2 * finrank F (mixedGrayCode M C) - (α + 2 * β), d]]_q`. -/
theorem quantum_code_of_toSkewPoly_and_skew_rightDvd {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F]
    [Fintype F] [DecidableEq F] [Algebra (ZMod p) F] [Fintype I] [DecidableEq I]
    {α_b β_b : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α_b β_b)
    (Θ : F ≃+* F) {k α β : ℕ} [NeZero α] [NeZero β]
    (hΘk : Θ.toRingHom^[k] = RingHom.id F) (hcop : Nat.Coprime α k)
    (hΘβ : Θ.toRingHom^[β] = RingHom.id F)
    {M : Matrix (Fin 2) (Fin 2) F} {γ : F} (hγ : γ ≠ 0)
    (hM : M * Mᵀ = γ • (1 : Matrix (Fin 2) (Fin 2) F))
    {f : F[X]} (hf : f ∣ Polynomial.X ^ α - 1)
    (hskew : ∃ h : SkewPoly F Θ.toRingHom, h * toSkewPoly Θ.toRingHom f = X ^ α - 1)
    (hfrev : f * f.reverse ∣ Polynomial.X ^ α - 1)
    {g₁ g₂ h₁ h₂ : SkewPoly F Θ.toRingHom}
    (hh₁g₁ : h₁ * g₁ = X ^ β - 1) (hh₂g₂ : h₂ * g₂ = X ^ β - 1)
    (hdvd₁ : ∃ q₁ : SkewPoly F Θ.toRingHom, q₁ * (X ^ β - 1) = skewDagger Θ.toRingHom h₁ * h₁)
    (hdvd₂ : ∃ q₂ : SkewPoly F Θ.toRingHom, q₂ * (X ^ β - 1) = skewDagger Θ.toRingHom h₂ * h₂) :
    let C := mixedCodeProd (skewCyclicCodeOfGenPoly Θ.toRingHom α (toSkewPoly Θ.toRingHom f))
      (ringCodeFromComps (skewCyclicCodeOfGenPoly Θ.toRingHom β g₁)
        (skewCyclicCodeOfGenPoly Θ.toRingHom β g₂))
    HasMixedGrayCSSCode α_b β_b M C := by
  dsimp only
  rw [skewCyclicCodeOfGenPoly_toSkewPoly_eq_cyclicCodeOfGenPoly Θ.toRingHom hΘk hcop hf hskew]
  exact quantum_code_of_cyclic_and_skew_rightDvd hαβ Θ hΘβ hγ hM hf hfrev hh₁g₁ hh₂g₂ hdvd₁ hdvd₂

/-- Self-dual boundary witness (`α = 2`, `β = 0` over `ZMod 2` with `f = X + 1`): every hypothesis
of Corollary 2 holds with `2 * finrank (mixedGrayCode 1 C) = α + 2 * β`, yielding a `[[2, 0, 0]]_2`
CSS code whose true CSS distance is `cssMinDist = 0 < 2 = hammingMinDist`. -/
theorem selfDualZeroQuantumDimCounterexample :
    let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
    let α_b := Module.Basis.singleton (Fin 1) (ZMod 2)
    let f : (ZMod 2)[X] := Polynomial.X + 1
    let C : MixedLinearCode (ZMod 2) 2 0 :=
      mixedCodeProd (TauCeti.cyclicCodeOfGenPoly 2 f)
        (ringCodeFromComps (skewCyclicCodeOfGenPoly (RingHom.id (ZMod 2)) 0 1)
          (skewCyclicCodeOfGenPoly (RingHom.id (ZMod 2)) 0 1))
    let φC := mixedGrayCode (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) C
    f * f.reverse ∣ Polynomial.X ^ 2 - 1 ∧
      2 * Module.finrank (ZMod 2) φC = 2 + 2 * 0 ∧
      (∃ Q : Submodule ℂ (EuclideanSpace ℂ (Fin (2 + 2 * 0) → Fin 1 → ZMod 2)),
        HasQuantumParameters Q α_b α_b 0 0) ∧
      cssMinDist φC φC = 0 ∧
      (φC : Set (Fin (2 + 2 * 0) → ZMod 2)).hammingMinDist = 2 := by
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  let α_b := Module.Basis.singleton (Fin 1) (ZMod 2)
  let f : (ZMod 2)[X] := Polynomial.X + 1
  let C : MixedLinearCode (ZMod 2) 2 0 :=
    mixedCodeProd (TauCeti.cyclicCodeOfGenPoly 2 f)
      (ringCodeFromComps (skewCyclicCodeOfGenPoly (RingHom.id (ZMod 2)) 0 1)
        (skewCyclicCodeOfGenPoly (RingHom.id (ZMod 2)) 0 1))
  let φC := mixedGrayCode (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) C
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    rw [← Polynomial.C_ofNat]; simp [show (2 : ZMod 2) = 0 by decide]
  have hm1 : (-1 : (ZMod 2)[X]) = 1 := by
    calc (-1 : (ZMod 2)[X]) = 1 - 2 := by ring
      _ = 1 := by rw [h2, sub_zero]
  have hfac : (Polynomial.X : (ZMod 2)[X]) ^ 2 - 1 = f * f := by
    calc (Polynomial.X : (ZMod 2)[X]) ^ 2 - 1
        = Polynomial.X ^ 2 + 2 * Polynomial.X + 1 := by
          rw [h2, zero_mul, add_zero, sub_eq_add_neg, hm1]
      _ = f * f := by dsimp [f]; ring
  have hfrev_eq : f.reverse = f := by
    have hfdeg : f.natDegree = 1 := Polynomial.natDegree_X_add_C 1
    ext i; rw [Polynomial.coeff_reverse, hfdeg]
    rcases i with _ | _ | i
    · simp [f, Polynomial.coeff_one]
    · simp [f, Polynomial.coeff_one]
    · rw [Polynomial.revAt_eq_self_of_lt (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hfdeg]; omega)]
  have hfrev_dvd : f * f.reverse ∣ Polynomial.X ^ 2 - 1 :=
    ⟨1, by rw [hfrev_eq, mul_one]; exact hfac⟩
  have hC'_eq : TauCeti.cyclicCodeOfGenPoly 2 f = singleParityCheckCode (ZMod 2) (Fin 2) := by
    have hf_sub : f = Polynomial.X - 1 := by dsimp [f]; rw [sub_eq_add_neg, hm1]
    rw [hf_sub]; exact TauCeti.cyclicCodeOfGenPoly_X_sub_one 2
  have hmap : ∀ (l : MixedWord (ZMod 2) 2 0) (i : Fin (2 + 2 * 0)),
      mixedGrayMap (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) l i = l.1 ⟨i.1, i.2⟩ := fun l i ↦ by
    have hi : i = Fin.castAdd (2 * 0) ⟨i.1, i.2⟩ := Fin.ext rfl
    conv_lhs => rw [hi, mixedGrayMap_apply_castAdd]
  have hφC_eq : φC = singleParityCheckCode (ZMod 2) (Fin 2) := by
    ext v
    rw [mem_mixedGrayCode_iff]
    refine ⟨?_, fun hv ↦
      ⟨(v, 0), ⟨by rwa [hC'_eq], Submodule.zero_mem _⟩, funext fun i ↦ hmap (v, 0) i⟩⟩
    rintro ⟨l, hl, rfl⟩
    have hl1 : l.1 ∈ singleParityCheckCode (ZMod 2) (Fin 2) := hC'_eq ▸ hl.1
    exact (funext fun i ↦ hmap l i) ▸ hl1
  have hsd : φC.euclideanDual = φC := by
    rw [hφC_eq, TauCeti.euclideanDual_singleParityCheckCode]; ext x
    rw [TauCeti.mem_repetitionCode, TauCeti.mem_singleParityCheckCode, Fin.sum_univ_two]
    refine ⟨fun ⟨a, ha⟩ ↦ by subst ha; change a + a = 0; revert a; decide, fun hx ↦ ?_⟩
    have h01 : x 0 = x 1 := (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) (x 0) (x 1) hx
    exact ⟨x 0, funext fun i ↦ by fin_cases i <;> [rfl; exact h01]⟩
  have hfin : Module.finrank (ZMod 2) φC = 1 := by
    rw [hφC_eq, TauCeti.finrank_singleParityCheckCode, Fintype.card_fin]
  have hαα : FiniteField.IsTraceDualBasis 2 α_b α_b := by
    rw [FiniteField.isTraceDualBasis_def]; intro i j; cases Subsingleton.elim i j
    simp [α_b, Module.Basis.singleton_apply]
  have hdist0 : cssMinDist φC φC = 0 := cssMinDist_eq_zero_of_eq_euclideanDual hsd.symm
  have hham : (φC : Set (Fin (2 + 2 * 0) → ZMod 2)).hammingMinDist = 2 := by
    rw [hφC_eq]
    exact TauCeti.hammingMinDist_singleParityCheckCode (F := ZMod 2) (ι := Fin 2) (by simp)
  have hbase := hasQuantumParameters_cssCode hαα hsd.le
  refine ⟨hfrev_dvd, by rw [hfin], ⟨cssCode α_b φC φC, by simpa [hfin, hdist0] using hbase⟩,
    hdist0, hham⟩

end QuantumCodeTheorems

/-! ### 6. Remark 1 on code length parity (lines 403–410) -/

section LengthParityRemark

/-- Every positive integer `N ≥ 1` (including every odd integer) is realizable as `α + 2 * β` with
`1 ≤ α`. -/
theorem exists_mixed_length_eq {N : ℕ} (hN : 1 ≤ N) :
    ∃ α β : ℕ, 1 ≤ α ∧ α + 2 * β = N :=
  ⟨N, 0, hN, by omega⟩

/-- Every integer `N ≥ 3` is realizable as `α + 2 * β` with both `1 ≤ α` and `1 ≤ β`. -/
theorem exists_mixed_length_eq_pos_beta {N : ℕ} (hN : 3 ≤ N) :
    ∃ α β : ℕ, 1 ≤ α ∧ 1 ≤ β ∧ α + 2 * β = N :=
  ⟨N - 2, 1, by omega, le_rfl, by omega⟩

/-- No purely $\mathcal{R}$-code Gray image of length `2 * β` can have odd length. -/
theorem not_exists_two_mul_eq_of_odd {N : ℕ} (hN : Odd N) : ¬ ∃ β : ℕ, 2 * β = N := by
  rintro ⟨β, rfl⟩; obtain ⟨m, hm⟩ := hN; omega

/-- For total length `60`, a purely $\mathcal{R}$-code Gray image (`2 * β = 60`) uniquely forces
`β = 30`. -/
theorem two_mul_eq_sixty_iff (β : ℕ) : 2 * β = 60 ↔ β = 30 := by omega

/-- There are finitely many pairs `(α, β) : ℕ × ℕ` with `α + 2 * β = 60`. -/
theorem finite_mixed_length_sixty : {p : ℕ × ℕ | p.1 + 2 * p.2 = 60}.Finite := by
  refine Set.Finite.subset ((Set.finite_Iic 60).prod (Set.finite_Iic 30)) ?_
  rintro ⟨α, β⟩ h
  simp only [Set.mem_ofPred_eq] at h
  simp only [Set.mem_prod, Set.mem_Iic]
  omega

/-- There are exactly `31` pairs `(α, β) : ℕ × ℕ` with `α + 2 * β = 60` (and `30` with
`1 ≤ α`). -/
theorem natCard_mixed_length_sixty :
    Nat.card {p : ℕ × ℕ | p.1 + 2 * p.2 = 60} = 31 ∧
      Nat.card {p : ℕ × ℕ | 1 ≤ p.1 ∧ p.1 + 2 * p.2 = 60} = 30 := by
  have heq1 : {p : ℕ × ℕ | p.1 + 2 * p.2 = 60} =
      (((Finset.range 31).image (fun β ↦ (60 - 2 * β, β))) : Set (ℕ × ℕ)) := by
    ext ⟨α, β⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_range, Set.mem_image,
      Set.mem_Iio, Prod.mk.injEq]
    constructor
    · intro h; exact ⟨β, by omega, by omega, rfl⟩
    · rintro ⟨b, hb, rfl, rfl⟩; omega
  have heq2 : {p : ℕ × ℕ | 1 ≤ p.1 ∧ p.1 + 2 * p.2 = 60} =
      (((Finset.range 30).image (fun β ↦ (60 - 2 * β, β))) : Set (ℕ × ℕ)) := by
    ext ⟨α, β⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_range, Set.mem_image,
      Set.mem_Iio, Prod.mk.injEq]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨β, by omega, by omega, rfl⟩
    · rintro ⟨b, hb, rfl, rfl⟩; omega
  have hinj : Function.Injective (fun β : ℕ ↦ (60 - 2 * β, β)) := fun _ _ h ↦ (Prod.mk.inj h).2
  rw [heq1, heq2, Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    Set.ncard_coe_finset, Finset.card_image_of_injective _ hinj,
    Finset.card_image_of_injective _ hinj, Finset.card_range, Finset.card_range]
  exact ⟨rfl, rfl⟩

end LengthParityRemark

end Papers.arxiv_2305_10404
