module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedek Kovács, Zoltán Lóránt Nagy,
   "Avoiding intersections of given size in finite affine spaces AG(n,2)", arXiv:2305.05632v3,
   https://arxiv.org/abs/2305.05632, DOI: https://doi.org/10.1016/j.jcta.2024.105959. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
public import Papers.arxiv_2305_05632.Defs
public import Papers.arxiv_2305_05632.FullFlats
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Forcing Power-of-Two Flat Intersections in $\mathrm{AG}(n, 2)$

This module formalizes the remaining Section 4 results of `arXiv:2305.05632v3` on forcing
$[k, 2^{k - \ell}]$-flats in $\mathrm{AG}(n, 2)$ for $\ell \ge 1$: Theorem `halfflat`, iterative
subspace extension, Euler-function positivity, Theorems `induced_power2_flat` and `2hatvany`,
sharpness at $D = 1 / 2^{\ell - 1}$, and the resolved $\ell = 1$ case
$\lim_{n \to \infty} \rho(n; k, 2^{k - 1}) = 1$ of Conjecture 1.11 (`maincon`) under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2305_05632.exists_popular_compl_diff`, `Papers.arxiv_2305_05632.halfflat`:
  popular $S \times S^c$ difference direction and forcing of half-full $k$-flats $[k, 2^{k - 1}]$
  (Theorem `halfflat`).
* `Papers.arxiv_2305_05632.exists_subspace_parallelFlatCount_step`,
  `Papers.arxiv_2305_05632.exists_subspace_parallelFlatCount_one_ge`: iterative subspace
  extension preserving parallel $[d, t_0]$-flat counts by pairing with empty cosets.
* `Papers.arxiv_2305_05632.eulerFunction_half_pos`,
  `Papers.arxiv_2305_05632.eulerFunction_half_le_prod`: positivity of $\phi(1/2)$ and finite
  product lower bound.
* `Papers.arxiv_2305_05632.induced_power2_flat`, `Papers.arxiv_2305_05632.two_pow_sub_flat`,
  `Papers.arxiv_2305_05632.induced_power2_flat_sharpness`: forcing intervals, asymptotic spectrum
  density $\rho(n; k, 2^{k - \ell}) \ge (1 - \varepsilon) / 2^{\ell - 1}$, and sharpness at
  $D = 1 / 2^{\ell - 1}$ (Theorems `induced_power2_flat`, `2hatvany`, and Remark).
* `Papers.arxiv_2305_05632.forcingSpectrumDensityConjecture_two_pow_pred`:
  the resolved $\ell = 1$ case $\lim_{n \to \infty} \rho(n; k, 2^{k - 1}) = 1$ of Conjecture
  `maincon`.

## Source correspondence

* Theorem 1.9 (`halfflat`, `main.tex`, lines 209–211, 568–591):
  `exists_popular_compl_diff`, `halfflat`.
* Theorems 4.5 (`induced_power2_flat`), 1.8 (`2hatvany`), and Remark 4.6
  (`main.tex`, lines 203–205, 595–637):
  `exists_subspace_parallelFlatCount_one_ge`, `induced_power2_flat`, `two_pow_sub_flat`,
  `induced_power2_flat_sharpness`.
* Resolved $\ell = 1$ case of Conjecture 1.11 (`maincon`, `main.tex`,
  lines 207, 227–229): `forcingSpectrumDensityConjecture_two_pow_pred`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_05632

/-! ### Characteristic-$2$ Vector Space Helpers -/

private theorem zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 :=
  match c with
  | 0 => .inl rfl
  | 1 => .inr rfl

private theorem char2_add_self {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x : V) :
    x + x = 0 := by
  calc x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
    _ = ((1 : ZMod 2) + 1) • x := (add_smul 1 1 x).symm
    _ = (0 : ZMod 2) • x := by rw [show (1 : ZMod 2) + 1 = 0 by decide]
    _ = 0 := zero_smul _ x

private theorem char2_sub_eq_add {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x y : V) :
    x - y = x + y := by
  rw [sub_eq_add_neg, (eq_neg_iff_add_eq_zero.mpr (char2_add_self y)).symm]

private theorem char2_add_eq_zero_iff {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {x y : V} : x + y = 0 ↔ x = y := by
  rw [← char2_sub_eq_add, sub_eq_zero]

/-! ### Half-Full $k$-Flats (Theorem `halfflat`) -/

/-- For every subset $S \subseteq \mathbb{F}_2^n$ with $1 \le |S| < 2^n$, some nonzero direction
$d \in \mathbb{F}_2^n \setminus \{0\}$ yields at least $|S|(2^n - |S|) / 2^n$ parallel
$[1, 1]$-flats in direction $d$. -/
theorem exists_popular_compl_diff {n : ℕ} {S : Finset (Fin n → ZMod 2)}
    (hS1 : 1 ≤ S.card) (hS2 : S.card < 2 ^ n) :
    ∃ d : Fin n → ZMod 2, d ≠ 0 ∧
      ((S.card : ℝ) * ((2 : ℝ) ^ n - (S.card : ℝ))) / (2 : ℝ) ^ n ≤
        (parallelFlatCount (Submodule.span (ZMod 2) {d}) 1 S : ℝ) := by
  classical
  have h2pow_gt1 : 1 < 2 ^ n := by omega
  let U : Finset (Fin n → ZMod 2) := Finset.univ.erase 0
  have hUcard : U.card = 2 ^ n - 1 := by simp [U]
  have hUpos : 0 < U.card := by omega
  have hUreal_le : (U.card : ℝ) ≤ (2 : ℝ) ^ n := by
    rw [hUcard, Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    linarith
  have hcount : ∀ d ∈ U,
      parallelFlatCount (Submodule.span (ZMod 2) {d}) 1 S =
        (S.filter (fun x ↦ x + d ∈ Sᶜ)).card := by
    intro d hd
    have hd0 : d ≠ 0 := Finset.ne_of_mem_erase hd
    rw [parallelFlatCount_span_one_eq S hd0]
    have hsplit := Finset.card_filter_add_card_filter_not (s := S) (p := fun x ↦ x + d ∈ S)
    rw [← two_mul_diffPairCount_eq S hd0] at hsplit
    have hfilt : S.filter (fun x ↦ x + d ∈ Sᶜ) = S.filter (fun x ↦ ¬(x + d ∈ S)) := by
      ext x; simp
    rw [hfilt]; omega
  have hsum_nat : ∑ d ∈ U, parallelFlatCount (Submodule.span (ZMod 2) {d}) 1 S =
      S.card * (2 ^ n - S.card) := by
    rw [Finset.sum_congr rfl hcount]
    have hcomm : ∑ d ∈ U, (S.filter (fun x ↦ x + d ∈ Sᶜ)).card =
        ∑ x ∈ S, (U.filter (fun d ↦ x + d ∈ Sᶜ)).card := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]; exact Finset.sum_comm
    rw [hcomm]
    have hinner : ∀ x ∈ S, (U.filter (fun d ↦ x + d ∈ Sᶜ)).card = 2 ^ n - S.card := by
      intro x hx
      have hbij : (U.filter (fun d ↦ x + d ∈ Sᶜ)).card = Sᶜ.card := by
        refine Finset.card_bij (fun d _ ↦ x + d) (fun d hd ↦ (Finset.mem_filter.mp hd).2)
            (fun _ _ _ _ h ↦ add_left_cancel h) (fun y hy ↦ ?_)
        refine ⟨x + y, ?_, by rw [← add_assoc, char2_add_self, zero_add]⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_erase.mpr ⟨fun h0 ↦ ?_, Finset.mem_univ _⟩, ?_⟩
        · exact (Finset.mem_compl.mp hy) ((char2_add_eq_zero_iff.mp h0) ▸ hx)
        · rw [← add_assoc, char2_add_self, zero_add]; exact hy
      rw [hbij, Finset.card_compl, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
  have hsum_real : ∑ d ∈ U, (parallelFlatCount (Submodule.span (ZMod 2) {d}) 1 S : ℝ) =
      (S.card : ℝ) * ((2 : ℝ) ^ n - (S.card : ℝ)) := by
    have hcast : (∑ d ∈ U, (parallelFlatCount (Submodule.span (ZMod 2) {d}) 1 S : ℝ)) =
        ((S.card * (2 ^ n - S.card) : ℕ) : ℝ) := by exact_mod_cast hsum_nat
    rw [hcast, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_ofNat]
  by_contra hall
  push Not at hall
  have hlt := Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hUpos)
    (fun d hd ↦ hall d (Finset.ne_of_mem_erase hd))
  rw [Finset.sum_const, nsmul_eq_mul, hsum_real] at hlt
  have hnum_nonneg : 0 ≤ (S.card : ℝ) * ((2 : ℝ) ^ n - (S.card : ℝ)) := by
    have : (S.card : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hS2.le
    nlinarith [Nat.cast_nonneg (α := ℝ) S.card]
  have hle : (U.card : ℝ) * (((S.card : ℝ) * ((2 : ℝ) ^ n - (S.card : ℝ))) / (2 : ℝ) ^ n) ≤
      (S.card : ℝ) * ((2 : ℝ) ^ n - (S.card : ℝ)) := by
    calc (U.card : ℝ) * (((S.card : ℝ) * ((2 : ℝ) ^ n - (S.card : ℝ))) / (2 : ℝ) ^ n)
        ≤ (2 : ℝ) ^ n * (((S.card : ℝ) * ((2 : ℝ) ^ n - (S.card : ℝ))) / (2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_right hUreal_le (by positivity)
      _ = (S.card : ℝ) * ((2 : ℝ) ^ n - (S.card : ℝ)) := by field_simp
  linarith

/-- **Theorem `halfflat`**: For every $k \ge 2$, there exists a constant $C > 0$ such that
$[n, m]_2 \to [k, 2^{k - 1}]$ whenever $k \le n$ and
$C \cdot 2^{n (1 - 1 / 2^{k - 2})} \le m \le 2^n - C \cdot 2^{n (1 - 1 / 2^{k - 2})}$. -/
theorem halfflat {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n m : ℕ}, k ≤ n →
      C * (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / (2 : ℝ) ^ (k - 2))) ≤ (m : ℝ) →
      (m : ℝ) ≤ (2 : ℝ) ^ n - C * (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / (2 : ℝ) ^ (k - 2))) →
      IsForcing (ZMod 2) n m k (2 ^ (k - 1)) := by
  refine ⟨5, by norm_num, fun {n m} hkn hm1 hm2 ↦ ?_⟩
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / (2 : ℝ) ^ (k - 2))) := by positivity
  have hm1_nat : 1 ≤ m := by
    have : 0 < m := by exact_mod_cast (show (0 : ℝ) < (m : ℝ) by nlinarith)
    omega
  have hm_lt_nat : m < 2 ^ n := by
    exact_mod_cast (show (m : ℝ) < (2 : ℝ) ^ n by nlinarith)
  rw [isForcing_iff]
  intro S hScard
  obtain ⟨d, hd, hpar⟩ :=
    exists_popular_compl_diff (hScard.symm ▸ hm1_nat) (hScard.symm ▸ hm_lt_nat)
  rw [hScard] at hpar
  let L : Submodule (ZMod 2) (Fin n → ZMod 2) := Submodule.span (ZMod 2) {d}
  have hthresh : (5 / 2 : ℝ) * (2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) * (1 - 1 / (2 : ℝ) ^ (k - 2))) ≤
      (parallelFlatCount L 1 S : ℝ) := by
    have hprod_ge : (5 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / (2 : ℝ) ^ (k - 2))) *
        (2 : ℝ) ^ n ≤ (m : ℝ) * ((2 : ℝ) ^ n - (m : ℝ)) := by
      let A : ℝ := 5 * (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / (2 : ℝ) ^ (k - 2)))
      have hquad : A * ((2 : ℝ) ^ n - A) ≤ (m : ℝ) * ((2 : ℝ) ^ n - (m : ℝ)) := by
        have hmA1 : A ≤ (m : ℝ) := hm1
        have hmA2 : (m : ℝ) ≤ (2 : ℝ) ^ n - A := hm2
        nlinarith
      have hhalf : (2 : ℝ) ^ n / 2 ≤ (2 : ℝ) ^ n - A := by
        have : A ≤ (2 : ℝ) ^ n - A := hm1.trans hm2
        linarith
      calc (5 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / (2 : ℝ) ^ (k - 2))) * (2 : ℝ) ^ n
          = A * ((2 : ℝ) ^ n / 2) := by dsimp [A]; ring
        _ ≤ A * ((2 : ℝ) ^ n - A) := mul_le_mul_of_nonneg_left hhalf (by positivity)
        _ ≤ (m : ℝ) * ((2 : ℝ) ^ n - (m : ℝ)) := hquad
    have hdiv_ge : (5 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / (2 : ℝ) ^ (k - 2))) ≤
        ((m : ℝ) * ((2 : ℝ) ^ n - (m : ℝ))) / (2 : ℝ) ^ n := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]; exact hprod_ge
    have hmono : (2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) * (1 - 1 / (2 : ℝ) ^ (k - 2))) ≤
        (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / (2 : ℝ) ^ (k - 2))) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hn_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      have hinv : 1 / (2 : ℝ) ^ (k - 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
      exact mul_le_mul_of_nonneg_right hn_le (by linarith)
    exact ((mul_le_mul_of_nonneg_left hmono (by norm_num)).trans hdiv_ge).trans hpar
  have hforce : IsForcing (ZMod 2) (n - 1) (parallelFlatCount L 1 S) (k - 1) (2 ^ (k - 1)) :=
    order2 (k := k - 1) (n := n - 1) (by omega) (by omega) (by
      rwa [show k - 1 - 1 = k - 2 by omega])
  obtain ⟨H, hH, hcard⟩ :=
    exists_kFlat_of_parallelFlatCount_forcing L (finrank_span_singleton hd) (by omega) S hforce
  exact ⟨H, hH, by simpa using hcard⟩

/-! ### Iterative Subspace Extension for Parallel Flat Counts -/

/-- **General subspace-extension step** (reusable for any $t_0 \ge 1$, e.g. $t_0 = 1$ or $t_0 = 3$):
Given a $d$-dimensional subspace $L \le \mathbb{F}_2^n$ with $d < n$ and $|S| \le 2^{n - d}$, there
exists a $(d + 1)$-dimensional subspace $L' \ge L$ such that
$F_{d + 1, t_0}(S; L') \ge F_{d, t_0}(S; L) \cdot (2^{n - d} - |S|) / 2^{n - d}$. -/
theorem exists_subspace_parallelFlatCount_step {n d t₀ : ℕ} (ht₀ : 1 ≤ t₀) (hdn : d < n)
    (L : Submodule (ZMod 2) (Fin n → ZMod 2)) (hL : Module.finrank (ZMod 2) L = d)
    (S : Finset (Fin n → ZMod 2)) (hm : S.card ≤ 2 ^ (n - d)) :
    ∃ L' : Submodule (ZMod 2) (Fin n → ZMod 2),
      L ≤ L' ∧ Module.finrank (ZMod 2) L' = d + 1 ∧
      ((parallelFlatCount L t₀ S : ℝ) * ((2 : ℝ) ^ (n - d) - (S.card : ℝ))) /
          (2 : ℝ) ^ (n - d) ≤
        (parallelFlatCount L' t₀ S : ℝ) := by
  classical
  let Q := (Fin n → ZMod 2) ⧸ L
  have hQdim : Module.finrank (ZMod 2) Q = n - d := by
    have hq := Submodule.finrank_quotient_add_finrank L
    change Module.finrank (ZMod 2) Q + Module.finrank (ZMod 2) L =
        Module.finrank (ZMod 2) (Fin n → ZMod 2) at hq
    rw [Module.finrank_fin_fun, hL] at hq
    omega
  have hQcard : Fintype.card Q = 2 ^ (n - d) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), hQdim, ZMod.card]
  have h2pow_gt1 : 1 < 2 ^ (n - d) := by
    calc 1 < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (n - d) := Nat.pow_le_pow_right (by omega) (by omega)
  let U : Finset Q := Finset.univ.erase 0
  have hUcard : U.card = 2 ^ (n - d) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hQcard]
  have hUpos : 0 < U.card := by omega
  have hUreal_le : (U.card : ℝ) ≤ (2 : ℝ) ^ (n - d) := by
    rw [hUcard, Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    linarith
  let toCoset : Q → AffineSubspace (ZMod 2) (Fin n → ZMod 2) := fun q ↦
    Quotient.liftOn' q (cosetFlat L) fun _ _ hxy ↦
      cosetFlat_eq_iff.mpr ((Submodule.quotientRel_def L).mp hxy)
  have hmem_toCoset : ∀ (r : Q) (x : Fin n → ZMod 2),
      x ∈ toCoset r ↔ Submodule.Quotient.mk x = r := fun r x ↦ by
    refine Quotient.inductionOn' r fun y ↦ ?_
    change x ∈ cosetFlat L y ↔ Submodule.Quotient.mk x = Submodule.Quotient.mk y
    rw [mem_cosetFlat_iff, Submodule.Quotient.eq]
  let A : Finset Q := Finset.univ.filter fun q ↦ (flatInter S (toCoset q)).card = t₀
  let B : Finset Q := Finset.univ.filter fun q ↦ (flatInter S (toCoset q)).card = 0
  have hcard_eq : ∀ t : ℕ, (Finset.univ.filter fun q : Q ↦
      (flatInter S (toCoset q)).card = t).card = parallelFlatCount L t S := by
    intro t
    rw [parallelFlatCount_def]
    refine Finset.card_bij (fun q _ ↦ toCoset q) (fun q hq ↦ ?_)
        (fun q₁ _ q₂ _ heq ↦ ?_) (fun H hH ↦ ?_)
    · rw [Finset.mem_filter] at hq ⊢
      refine ⟨Finset.mem_univ _, ?_, ?_, hq.2⟩
      · exact Quotient.inductionOn' q fun x ↦ cosetFlat_ne_bot L x
      · exact Quotient.inductionOn' q fun x ↦ cosetFlat_direction L x
    · refine Quotient.inductionOn₂' q₁ q₂ (fun x y hxy ↦ ?_) heq
      change Submodule.Quotient.mk x = Submodule.Quotient.mk y
      exact (Submodule.Quotient.eq L).mpr (cosetFlat_eq_iff.mp hxy)
    · rw [Finset.mem_filter] at hH
      obtain ⟨x, hx⟩ := (AffineSubspace.nonempty_iff_ne_bot H).mpr hH.2.1
      have hHx : H = cosetFlat L x := by rw [← hH.2.2.1, cosetFlat_direction_eq hx]
      refine ⟨Submodule.Quotient.mk x, ?_, hHx.symm⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change (flatInter S (cosetFlat L x)).card = t
      rw [← hHx]
      exact hH.2.2.2
  have hAcard : A.card = parallelFlatCount L t₀ S := hcard_eq t₀
  have hBge : 2 ^ (n - d) - S.card ≤ B.card := by
    rw [hcard_eq 0, ← hL]; exact parallelFlatCount_zero_ge L S
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro q hqA hqB
    rw [Finset.mem_filter] at hqA hqB; omega
  let extSub : Q → Submodule (ZMod 2) (Fin n → ZMod 2) := fun u ↦
    (Submodule.span (ZMod 2) ({u} : Set Q)).comap L.mkQ
  have hext_le : ∀ u : Q, L ≤ extSub u := fun u x hx ↦ by
    change Submodule.Quotient.mk x ∈ Submodule.span (ZMod 2) ({u} : Set Q)
    rw [(Submodule.Quotient.mk_eq_zero L).mpr hx]; exact Submodule.zero_mem _
  have hext_dim : ∀ u ∈ U, Module.finrank (ZMod 2) (extSub u) = d + 1 := by
    intro u hu
    let W' : Submodule (ZMod 2) Q := Submodule.span (ZMod 2) ({u} : Set Q)
    have hW'dim : Module.finrank (ZMod 2) W' = 1 :=
      finrank_span_singleton (Finset.ne_of_mem_erase hu)
    let φ : extSub u →ₗ[ZMod 2] W' := (L.mkQ.domRestrict (extSub u)).codRestrict W' fun v ↦ v.2
    have hφ_surj : Function.Surjective φ := by
      rintro ⟨w, hw⟩
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective L w
      exact ⟨⟨x, hw⟩, Subtype.ext rfl⟩
    have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker φ) = d := by
      let ψ : LinearMap.ker φ ≃ₗ[ZMod 2] L :=
        { toFun := fun v ↦ ⟨v.1.1,
            (Submodule.Quotient.mk_eq_zero L).mp (congrArg Subtype.val (LinearMap.mem_ker.mp v.2))⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          invFun := fun v ↦ ⟨⟨v.1, hext_le u v.2⟩, by
            rw [LinearMap.mem_ker]; apply Subtype.ext
            exact (Submodule.Quotient.mk_eq_zero L).mpr v.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [ψ.finrank_eq, hL]
    have hnull := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, hW'dim, hker_dim] at hnull
    omega
  have hcount_le : ∀ u ∈ U,
      (A.filter (fun a ↦ a + u ∈ B)).card ≤ parallelFlatCount (extSub u) t₀ S := by
    intro u hu
    have hu0 : u ≠ 0 := Finset.ne_of_mem_erase hu
    rw [parallelFlatCount_def]
    let liftFlat : Q → AffineSubspace (ZMod 2) (Fin n → ZMod 2) := fun q ↦
      cosetFlat (extSub u) (Quotient.out q)
    have hcoset_union : ∀ q : Q,
        flatInter S (liftFlat q) = flatInter S (toCoset q) ∪ flatInter S (toCoset (q + u)) := by
      intro q
      ext x
      simp only [liftFlat, mem_flatInter, Finset.mem_union, mem_cosetFlat_iff, hmem_toCoset]
      have hmk : Submodule.Quotient.mk (Quotient.out q) = q := Quotient.out_eq q
      have hmem_ext : x - Quotient.out q ∈ extSub u ↔
          Submodule.Quotient.mk x = q ∨ Submodule.Quotient.mk x = q + u := by
        change L.mkQ (x - Quotient.out q) ∈ Submodule.span (ZMod 2) ({u} : Set Q) ↔ _
        rw [Submodule.mem_span_singleton]
        constructor
        · rintro ⟨c, hc⟩
          have hsub : Submodule.Quotient.mk x - q = c • u := by
            simpa [Submodule.mkQ_apply, hmk] using hc.symm
          rcases zmod2_cases c with rfl | rfl
          · rw [zero_smul, sub_eq_zero] at hsub; exact .inl hsub
          · rw [one_smul, char2_sub_eq_add] at hsub
            right
            calc Submodule.Quotient.mk x = (Submodule.Quotient.mk x + q) + q := by
                  rw [add_assoc, char2_add_self, add_zero]
              _ = u + q := by rw [hsub]
              _ = q + u := add_comm _ _
        · rintro (h | h)
          · exact ⟨0, by simp [Submodule.mkQ_apply, hmk, h]⟩
          · refine ⟨1, ?_⟩
            rw [one_smul]
            change u = Submodule.Quotient.mk x - Submodule.Quotient.mk (Quotient.out q)
            rw [hmk, h, char2_sub_eq_add]
            calc u = u + (q + q) := by rw [char2_add_self, add_zero]
              _ = (q + u) + q := by abel
      rw [hmem_ext]; tauto
    have hdisj_coset : ∀ q : Q,
        Disjoint (flatInter S (toCoset q)) (flatInter S (toCoset (q + u))) := by
      intro q
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 : Submodule.Quotient.mk x = q := (hmem_toCoset q x).mp (mem_flatInter.mp hx1).2
      have h2 : Submodule.Quotient.mk x = q + u :=
        (hmem_toCoset (q + u) x).mp (mem_flatInter.mp hx2).2
      exact hu0 (by simpa using congrArg (· - q) (h1.symm.trans h2).symm)
    refine Finset.card_le_card_of_injOn liftFlat (fun q hq ↦ ?_) (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_)
    · rw [Finset.mem_coe, Finset.mem_filter] at hq ⊢
      refine ⟨Finset.mem_univ _, cosetFlat_ne_bot _ _, cosetFlat_direction _ _, ?_⟩
      rw [hcoset_union q, Finset.card_union_of_disjoint (hdisj_coset q),
        (Finset.mem_filter.mp hq.1).2, (Finset.mem_filter.mp hq.2).2, add_zero]
    · rw [Finset.mem_coe, Finset.mem_filter] at hq₁ hq₂
      have hdiff : L.mkQ (Quotient.out q₁ - Quotient.out q₂) ∈
          Submodule.span (ZMod 2) ({u} : Set Q) := cosetFlat_eq_iff.mp heq
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hdiff
      have hsub : q₁ - q₂ = c • u := by
        simpa [Submodule.mkQ_apply, Quotient.out_eq] using hc.symm
      rcases zmod2_cases c with rfl | rfl
      · rw [zero_smul, sub_eq_zero] at hsub; exact hsub
      · rw [one_smul, char2_sub_eq_add] at hsub
        have hq2_eq : q₂ = q₁ + u := by
          calc q₂ = (q₁ + q₁) + q₂ := by rw [char2_add_self, zero_add]
            _ = q₁ + (q₁ + q₂) := by abel
            _ = q₁ + u := by rw [hsub]
        exact absurd (hq2_eq ▸ hq₁.2) (Finset.disjoint_left.mp hAB_disj hq₂.1)
  have hsum_nat : ∑ u ∈ U, (A.filter (fun a ↦ a + u ∈ B)).card = A.card * B.card := by
    have hcomm : ∑ u ∈ U, (A.filter (fun a ↦ a + u ∈ B)).card =
        ∑ a ∈ A, (U.filter (fun u ↦ a + u ∈ B)).card := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]; exact Finset.sum_comm
    rw [hcomm]
    have hinner : ∀ a ∈ A, (U.filter (fun u ↦ a + u ∈ B)).card = B.card := by
      intro a ha
      refine Finset.card_bij (fun u _ ↦ a + u) (fun u hu ↦ (Finset.mem_filter.mp hu).2)
          (fun _ _ _ _ h ↦ add_left_cancel h) (fun b hb ↦ ?_)
      refine ⟨a + b, ?_, by rw [← add_assoc, char2_add_self, zero_add]⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_erase.mpr ⟨fun h0 ↦ ?_, Finset.mem_univ _⟩, ?_⟩
      · exact Finset.disjoint_left.mp hAB_disj ha ((char2_add_eq_zero_iff.mp h0) ▸ hb)
      · rw [← add_assoc, char2_add_self, zero_add]; exact hb
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
  have hsum_ge : (parallelFlatCount L t₀ S : ℝ) * ((2 : ℝ) ^ (n - d) - (S.card : ℝ)) ≤
      ∑ u ∈ U, (parallelFlatCount (extSub u) t₀ S : ℝ) := by
    have h1 : A.card * (2 ^ (n - d) - S.card) ≤ ∑ u ∈ U, parallelFlatCount (extSub u) t₀ S :=
      (Nat.mul_le_mul_left _ hBge).trans (hsum_nat.symm.trans_le (Finset.sum_le_sum hcount_le))
    have h1R : ((A.card * (2 ^ (n - d) - S.card) : ℕ) : ℝ) ≤
        ∑ u ∈ U, (parallelFlatCount (extSub u) t₀ S : ℝ) := by exact_mod_cast h1
    rw [hAcard, Nat.cast_mul, Nat.cast_sub hm, Nat.cast_pow, Nat.cast_ofNat] at h1R
    exact h1R
  have hex : ∃ u ∈ U,
      ((parallelFlatCount L t₀ S : ℝ) * ((2 : ℝ) ^ (n - d) - (S.card : ℝ))) /
          (2 : ℝ) ^ (n - d) ≤
        (parallelFlatCount (extSub u) t₀ S : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt := Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hUpos) hall
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have hnum_nonneg : 0 ≤ (parallelFlatCount L t₀ S : ℝ) * ((2 : ℝ) ^ (n - d) - (S.card : ℝ)) := by
      have hmR : (S.card : ℝ) ≤ (2 : ℝ) ^ (n - d) := by exact_mod_cast hm
      nlinarith [Nat.cast_nonneg (α := ℝ) (parallelFlatCount L t₀ S)]
    have hle : (U.card : ℝ) *
        (((parallelFlatCount L t₀ S : ℝ) * ((2 : ℝ) ^ (n - d) - (S.card : ℝ))) /
          (2 : ℝ) ^ (n - d)) ≤
        (parallelFlatCount L t₀ S : ℝ) * ((2 : ℝ) ^ (n - d) - (S.card : ℝ)) := by
      calc (U.card : ℝ) *
            (((parallelFlatCount L t₀ S : ℝ) * ((2 : ℝ) ^ (n - d) - (S.card : ℝ))) /
              (2 : ℝ) ^ (n - d))
          ≤ (2 : ℝ) ^ (n - d) *
            (((parallelFlatCount L t₀ S : ℝ) * ((2 : ℝ) ^ (n - d) - (S.card : ℝ))) /
              (2 : ℝ) ^ (n - d)) := mul_le_mul_of_nonneg_right hUreal_le (by positivity)
        _ = (parallelFlatCount L t₀ S : ℝ) * ((2 : ℝ) ^ (n - d) - (S.card : ℝ)) := by field_simp
    linarith
  obtain ⟨u, huU, hbound⟩ := hex
  exact ⟨extSub u, hext_le u, hext_dim u huU, hbound⟩

/-- Iterative subspace-selection bound (`eq:*` in the proof of Theorem `induced_power2_flat`):
for $1 \le d \le n$ and $1 \le |S| \le 2^{n - d + 1}$ (with $|S| < 2^n$), there exists a
$d$-dimensional subspace $L_d \le \mathbb{F}_2^n$ with
$F_{d, 1}(S; L_d) \ge |S| \prod_{j = 0}^{d - 1} (1 - |S| / 2^{n - j})$. -/
theorem exists_subspace_parallelFlatCount_one_ge {n : ℕ} :
    ∀ {d : ℕ}, 1 ≤ d → d ≤ n → ∀ {S : Finset (Fin n → ZMod 2)},
    1 ≤ S.card → S.card < 2 ^ n → S.card ≤ 2 ^ (n - d + 1) →
    ∃ L : Submodule (ZMod 2) (Fin n → ZMod 2),
      Module.finrank (ZMod 2) L = d ∧
      (S.card : ℝ) *
        ∏ j ∈ Finset.range d, (((2 : ℝ) ^ (n - j) - (S.card : ℝ)) / (2 : ℝ) ^ (n - j)) ≤
        (parallelFlatCount L 1 S : ℝ)
  | 0, hd, _, _, _, _, _ => by omega
  | 1, _, _, S, hS1, hS2, _ => by
      obtain ⟨v, hv, hbound⟩ := exists_popular_compl_diff hS1 hS2
      refine ⟨Submodule.span (ZMod 2) {v}, finrank_span_singleton hv, ?_⟩
      rw [Finset.prod_range_one, Nat.sub_zero]
      simpa [mul_div_assoc] using hbound
  | d + 2, _, hdn, S, hS1, hS2, hm => by
      have hm_prev : S.card ≤ 2 ^ (n - (d + 1) + 1) :=
        hm.trans (Nat.pow_le_pow_right (by omega) (by omega))
      obtain ⟨L, hLdim, hLbound⟩ :=
        exists_subspace_parallelFlatCount_one_ge (d := d + 1) (by omega) (by omega) hS1 hS2 hm_prev
      have hm_step : S.card ≤ 2 ^ (n - (d + 1)) := by
        rwa [← show n - (d + 2) + 1 = n - (d + 1) by omega]
      obtain ⟨L', _, hL'dim, hstep⟩ :=
        exists_subspace_parallelFlatCount_step (by omega : 1 ≤ 1) (by omega : d + 1 < n)
          L hLdim S hm_step
      refine ⟨L', hL'dim, ?_⟩
      rw [Finset.prod_range_succ, ← mul_assoc]
      have hfac_nonneg :
          0 ≤ ((2 : ℝ) ^ (n - (d + 1)) - (S.card : ℝ)) / (2 : ℝ) ^ (n - (d + 1)) := by
        have : (S.card : ℝ) ≤ (2 : ℝ) ^ (n - (d + 1)) := by exact_mod_cast hm_step
        exact div_nonneg (by linarith) (by positivity)
      calc (S.card : ℝ) *
            (∏ j ∈ Finset.range (d + 1),
              (((2 : ℝ) ^ (n - j) - (S.card : ℝ)) / (2 : ℝ) ^ (n - j))) *
            (((2 : ℝ) ^ (n - (d + 1)) - (S.card : ℝ)) / (2 : ℝ) ^ (n - (d + 1)))
          ≤ (parallelFlatCount L 1 S : ℝ) *
            (((2 : ℝ) ^ (n - (d + 1)) - (S.card : ℝ)) / (2 : ℝ) ^ (n - (d + 1))) :=
            mul_le_mul_of_nonneg_right hLbound hfac_nonneg
        _ = ((parallelFlatCount L 1 S : ℝ) * ((2 : ℝ) ^ (n - (d + 1)) - (S.card : ℝ))) /
            (2 : ℝ) ^ (n - (d + 1)) := (mul_div_assoc _ _ _).symm
        _ ≤ (parallelFlatCount L' 1 S : ℝ) := hstep

/-! ### Positivity and Product Lower Bound for the Euler Function at $1/2$ -/

private theorem partial_prod_one_sub_half_pow_ge (N : ℕ) :
    (1 / 4 : ℝ) ≤ ∏ j ∈ Finset.range N, (1 - (1 / 2 : ℝ) ^ (j + 1)) := by
  cases N with
  | zero => simp; norm_num
  | succ N =>
      rw [Finset.prod_range_succ', show 1 - (1 / 2 : ℝ) ^ (0 + 1) = 1 / 2 by norm_num]
      suffices htail : (1 / 2 : ℝ) ≤
          ∏ j ∈ Finset.range N, (1 - (1 / 2 : ℝ) ^ (j + 1 + 1)) by linarith
      have hstrong : ∀ m : ℕ, (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (m + 1) ≤
          ∏ j ∈ Finset.range m, (1 - (1 / 2 : ℝ) ^ (j + 1 + 1)) := by
        intro m
        induction m with
        | zero => simp; norm_num
        | succ m ih =>
            rw [Finset.prod_range_succ]
            have hfac_nonneg : 0 ≤ 1 - (1 / 2 : ℝ) ^ (m + 1 + 1) := by
              linarith [pow_le_one₀ (by positivity : (0 : ℝ) ≤ 1 / 2)
                (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := m + 1 + 1)]
            have hpow : (1 / 2 : ℝ) ^ (m + 1 + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (m + 1) := by
              rw [pow_succ']
            have hle : (1 / 2 : ℝ) ^ (m + 1) ≤ 1 / 2 := by
              calc (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m := by rw [pow_succ']
                _ ≤ (1 / 2 : ℝ) * 1 :=
                  mul_le_mul_of_nonneg_left
                    (pow_le_one₀ (by positivity) (by norm_num)) (by norm_num)
                _ = 1 / 2 := mul_one _
            have hsq_le : ((1 / 2 : ℝ) ^ (m + 1)) ^ 2 ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (m + 1) := by
              nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1) by positivity]
            calc (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (m + 1 + 1)
                ≤ ((1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (m + 1)) * (1 - (1 / 2 : ℝ) ^ (m + 1 + 1)) := by
                  rw [hpow]; nlinarith
              _ ≤ (∏ j ∈ Finset.range m, (1 - (1 / 2 : ℝ) ^ (j + 1 + 1))) *
                  (1 - (1 / 2 : ℝ) ^ (m + 1 + 1)) :=
                  mul_le_mul_of_nonneg_right ih hfac_nonneg
      linarith [hstrong N, show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (N + 1) by positivity]

/-- The Euler function value $\phi(1/2) = \prod_{k = 1}^{\infty} (1 - 2^{-k})$ is strictly positive
(in fact $\phi(1/2) \ge 1/4$). -/
theorem eulerFunction_half_pos : (0 : ℝ) < eulerFunction (1 / 2 : ℝ) := by
  have hprod := (hasProd_eulerFunction (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).tendsto_prod_nat
  linarith [ge_of_tendsto' hprod partial_prod_one_sub_half_pow_ge]

/-- Every finite partial product $\prod_{j = 0}^{N - 1} (1 - 2^{-(j + 1)})$ is bounded below by
$\phi(1/2)$. -/
theorem eulerFunction_half_le_prod (N : ℕ) :
    eulerFunction (1 / 2 : ℝ) ≤ ∏ j ∈ Finset.range N, (1 - (1 / 2 : ℝ) ^ (j + 1)) := by
  have hprod := (hasProd_eulerFunction (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).tendsto_prod_nat
  have hanti : Antitone (fun m : ℕ ↦ ∏ j ∈ Finset.range m, (1 - (1 / 2 : ℝ) ^ (j + 1))) :=
    antitone_nat_of_succ_le fun m ↦ by
      rw [Finset.prod_range_succ]
      have hfac_le : 1 - (1 / 2 : ℝ) ^ (m + 1) ≤ 1 := by
        linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1) by positivity]
      have hprod_nonneg : 0 ≤ ∏ j ∈ Finset.range m, (1 - (1 / 2 : ℝ) ^ (j + 1)) :=
        Finset.prod_nonneg fun j _ ↦ by
          linarith [pow_le_one₀ (by positivity : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := j + 1)]
      calc (∏ j ∈ Finset.range m, (1 - (1 / 2 : ℝ) ^ (j + 1))) * (1 - (1 / 2 : ℝ) ^ (m + 1))
          ≤ (∏ j ∈ Finset.range m, (1 - (1 / 2 : ℝ) ^ (j + 1))) * 1 :=
            mul_le_mul_of_nonneg_left hfac_le hprod_nonneg
        _ = ∏ j ∈ Finset.range m, (1 - (1 / 2 : ℝ) ^ (j + 1)) := mul_one _
  exact hanti.le_of_tendsto hprod N

/-! ### Power-of-Two Sub-Flats (Theorems `induced_power2_flat`, `2hatvany`, and Sharpness) -/

/-- **Theorem `induced_power2_flat`**: For every pair of integers $1 \le \ell < k$ and every
$0 < \varepsilon < 1$, there exists a constant $C > 0$ such that $[n, m]_2 \to [k, 2^{k - \ell}]$
whenever $k \le n$ and
$C \cdot 2^{n (1 - 1 / 2^{k - \ell - 1})} \le m \le ((1 - \varepsilon) / 2^{\ell - 1}) \cdot 2^n$.
-/
theorem induced_power2_flat {k ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ < k) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n m : ℕ}, k ≤ n →
      C * (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / (2 : ℝ) ^ (k - ℓ - 1))) ≤ (m : ℝ) →
      (m : ℝ) ≤ ((1 - ε) / (2 : ℝ) ^ (ℓ - 1)) * (2 : ℝ) ^ n →
      IsForcing (ZMod 2) n m k (2 ^ (k - ℓ)) := by
  let A : ℝ := (5 / 2 : ℝ) * (2 : ℝ) ^ (-((ℓ : ℝ) * (1 - 1 / (2 : ℝ) ^ (k - ℓ - 1))))
  let C : ℝ := A / (ε * eulerFunction (1 / 2 : ℝ))
  have hphi_pos : 0 < eulerFunction (1 / 2 : ℝ) := eulerFunction_half_pos
  have hA_pos : 0 < A := by positivity
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {n m} hkn hm1 hm2 ↦ ?_⟩
  have hm1_nat : 1 ≤ m := by
    have hpow : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / (2 : ℝ) ^ (k - ℓ - 1))) := by positivity
    have : 0 < m := by exact_mod_cast (show (0 : ℝ) < (m : ℝ) by nlinarith)
    omega
  have hm_le_pow_real : (m : ℝ) ≤ (1 - ε) * (2 : ℝ) ^ (n - ℓ + 1) := by
    have hpow_eq : ((1 - ε) / (2 : ℝ) ^ (ℓ - 1)) * (2 : ℝ) ^ n =
        (1 - ε) * (2 : ℝ) ^ (n - ℓ + 1) := by
      conv_lhs => rw [show n = (n - ℓ + 1) + (ℓ - 1) by omega, pow_add]
      field_simp
    rwa [hpow_eq] at hm2
  have hm_le_nat : m ≤ 2 ^ (n - ℓ + 1) := by
    exact_mod_cast (show (m : ℝ) ≤ (2 : ℝ) ^ (n - ℓ + 1) by
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (n - ℓ + 1) by positivity])
  have hm_lt_2n : m < 2 ^ n := by
    have hle1 : (1 - ε) / (2 : ℝ) ^ (ℓ - 1) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := ℓ - 1)]
    exact_mod_cast (show (m : ℝ) < (2 : ℝ) ^ n by
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ n by positivity])
  rw [isForcing_iff]
  intro S hScard
  obtain ⟨L, hLdim, hLbound⟩ :=
    exists_subspace_parallelFlatCount_one_ge hℓ (by omega : ℓ ≤ n)
      (hScard.symm ▸ hm1_nat) (hScard.symm ▸ hm_lt_2n) (hScard.symm ▸ hm_le_nat)
  rw [hScard] at hLbound
  have hprod_ge : ε * eulerFunction (1 / 2 : ℝ) ≤
      ∏ j ∈ Finset.range ℓ, (((2 : ℝ) ^ (n - j) - (m : ℝ)) / (2 : ℝ) ^ (n - j)) := by
    rw [show ℓ = (ℓ - 1) + 1 by omega, Finset.prod_range_succ]
    have hlast : ε ≤ ((2 : ℝ) ^ (n - (ℓ - 1)) - (m : ℝ)) / (2 : ℝ) ^ (n - (ℓ - 1)) := by
      rw [show n - (ℓ - 1) = n - ℓ + 1 by omega,
        le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (n - ℓ + 1))]
      linarith
    have hinit : ∏ j ∈ Finset.range (ℓ - 1), (1 - (1 / 2 : ℝ) ^ (j + 1)) ≤
        ∏ j ∈ Finset.range (ℓ - 1), (((2 : ℝ) ^ (n - j) - (m : ℝ)) / (2 : ℝ) ^ (n - j)) := by
      have hrev : ∏ j ∈ Finset.range (ℓ - 1), (1 - (1 / 2 : ℝ) ^ (j + 1)) =
          ∏ j ∈ Finset.range (ℓ - 1), (1 - (1 / 2 : ℝ) ^ ((ℓ - 1) - j)) := by
        refine Finset.prod_bij (fun j _ ↦ (ℓ - 1) - 1 - j) (fun j hj ↦ ?_)
            (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun j hj ↦ ?_) (fun j hj ↦ ?_)
        · rw [Finset.mem_range] at hj ⊢; omega
        · rw [Finset.mem_range] at hj₁ hj₂; omega
        · rw [Finset.mem_range] at hj
          exact ⟨(ℓ - 1) - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
        · rw [Finset.mem_range] at hj
          rw [show (ℓ - 1) - ((ℓ - 1) - 1 - j) = j + 1 by omega]
      rw [hrev]
      refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) (fun j hj ↦ ?_)
      · exact sub_nonneg.mpr (pow_le_one₀ (by positivity) (by norm_num))
      · rw [Finset.mem_range] at hj
        have hsub : ((2 : ℝ) ^ (n - j) - (m : ℝ)) / (2 : ℝ) ^ (n - j) =
            1 - (m : ℝ) / (2 : ℝ) ^ (n - j) := by
          rw [sub_div, div_self (by positivity)]
        rw [hsub]
        have hratio : (m : ℝ) / (2 : ℝ) ^ (n - j) ≤ (1 / 2 : ℝ) ^ ((ℓ - 1) - j) := by
          rw [show n - j = (n - ℓ + 1) + ((ℓ - 1) - j) by omega, pow_add, one_div, inv_pow,
            ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have hm1' : (m : ℝ) ≤ (2 : ℝ) ^ (n - ℓ + 1) := by exact_mod_cast hm_le_nat
          nlinarith [show (0 : ℝ) < (2 : ℝ) ^ ((ℓ - 1) - j) by positivity]
        linarith
    have hphi_le := eulerFunction_half_le_prod (ℓ - 1)
    calc ε * eulerFunction (1 / 2 : ℝ)
        ≤ ε * ∏ j ∈ Finset.range (ℓ - 1), (1 - (1 / 2 : ℝ) ^ (j + 1)) :=
          mul_le_mul_of_nonneg_left hphi_le hε0.le
      _ = (∏ j ∈ Finset.range (ℓ - 1), (1 - (1 / 2 : ℝ) ^ (j + 1))) * ε := mul_comm _ _
      _ ≤ (∏ j ∈ Finset.range (ℓ - 1), (((2 : ℝ) ^ (n - j) - (m : ℝ)) / (2 : ℝ) ^ (n - j))) *
          (((2 : ℝ) ^ (n - (ℓ - 1)) - (m : ℝ)) / (2 : ℝ) ^ (n - (ℓ - 1))) :=
          mul_le_mul hinit hlast hε0.le ((hphi_pos.le.trans hphi_le).trans hinit)
  have hpar_ge : (5 / 2 : ℝ) * (2 : ℝ) ^ (((n - ℓ : ℕ) : ℝ) * (1 - 1 / (2 : ℝ) ^ (k - ℓ - 1))) ≤
      (parallelFlatCount L 1 S : ℝ) := by
    have hA_eq : (5 / 2 : ℝ) * (2 : ℝ) ^ (((n - ℓ : ℕ) : ℝ) * (1 - 1 / (2 : ℝ) ^ (k - ℓ - 1))) =
        A * (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / (2 : ℝ) ^ (k - ℓ - 1))) := by
      dsimp [A]
      rw [mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < 2)]
      congr 2; rw [Nat.cast_sub (by omega : ℓ ≤ n)]; ring
    have hm_eps : A * (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / (2 : ℝ) ^ (k - ℓ - 1))) ≤
        (m : ℝ) * (ε * eulerFunction (1 / 2 : ℝ)) := by
      have hCmul : C * (ε * eulerFunction (1 / 2 : ℝ)) = A := by
        dsimp [C]; field_simp [hε0.ne', hphi_pos.ne']
      calc A * (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / (2 : ℝ) ^ (k - ℓ - 1)))
          = C * (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / (2 : ℝ) ^ (k - ℓ - 1))) *
              (ε * eulerFunction (1 / 2 : ℝ)) := by rw [← hCmul]; ring
        _ ≤ (m : ℝ) * (ε * eulerFunction (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right hm1 (by positivity)
    exact ((hA_eq.le.trans hm_eps).trans
      (mul_le_mul_of_nonneg_left hprod_ge (Nat.cast_nonneg m))).trans hLbound
  have hforce : IsForcing (ZMod 2) (n - ℓ) (parallelFlatCount L 1 S) (k - ℓ) (2 ^ (k - ℓ)) :=
    order2 (k := k - ℓ) (n := n - ℓ) (by omega) (by omega) hpar_ge
  obtain ⟨H, hH, hcard⟩ :=
    exists_kFlat_of_parallelFlatCount_forcing L hLdim (by omega) S hforce
  exact ⟨H, hH, by simpa using hcard⟩

/-- **Theorem `2hatvany`**: For every pair of integers $1 \le \ell < k$:
1. There exist constants $C > 0$ and $0 < D < 1$ such that $[n, m]_2 \to [k, 2^{k - \ell}]$ for all
   $k \le n$ and $C \cdot 2^{n (1 - 1 / 2^{k - \ell - 1})} \le m \le D \cdot 2^n$.
2. For every $\varepsilon > 0$ and all sufficiently large $n$, the forcing spectrum density
   satisfies $\rho(n; k, 2^{k - \ell}) \ge \frac{1 - \varepsilon}{2^{\ell - 1}}$. -/
theorem two_pow_sub_flat {k ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ < k) :
    (∃ C D : ℝ, 0 < C ∧ 0 < D ∧ D < 1 ∧
      ∀ {n m : ℕ}, k ≤ n →
        C * (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / (2 : ℝ) ^ (k - ℓ - 1))) ≤ (m : ℝ) →
        (m : ℝ) ≤ D * (2 : ℝ) ^ n →
        IsForcing (ZMod 2) n m k (2 ^ (k - ℓ))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (1 - ε) / (2 : ℝ) ^ (ℓ - 1) ≤ spectrumDensity (ZMod 2) n k (2 ^ (k - ℓ))) := by
  constructor
  · obtain ⟨C, hC, hforce⟩ := induced_power2_flat hℓ hℓk (ε := 1 / 2) (by norm_num) (by norm_num)
    refine ⟨C, (1 - 1 / 2 : ℝ) / (2 : ℝ) ^ (ℓ - 1), hC, by positivity, ?_, hforce⟩
    rw [div_lt_one (by positivity)]
    linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := ℓ - 1)]
  · intro ε hε
    by_cases hε1 : 1 ≤ ε
    · refine ⟨0, fun n _ ↦ ?_⟩
      exact (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)).trans
        (spectrumDensity_nonneg (ZMod 2) n k (2 ^ (k - ℓ)))
    · push Not at hε1
      let ε' : ℝ := ε / 2
      have hε'0 : 0 < ε' := by dsimp [ε']; linarith
      have hε'1 : ε' < 1 := by dsimp [ε']; linarith
      obtain ⟨C, hC, hforce⟩ := induced_power2_flat hℓ hℓk hε'0 hε'1
      have hlim : Filter.Tendsto
          (fun n : ℕ ↦ C * (2 : ℝ) ^ (-((n : ℝ) / (2 : ℝ) ^ (k - ℓ - 1))) +
            (2 : ℝ) / (2 : ℝ) ^ n)
          Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-((n : ℝ) / (2 : ℝ) ^ (k - ℓ - 1))))
            Filter.atTop (nhds 0) := by
          have hr : (2 : ℝ) ^ (-(1 / (2 : ℝ) ^ (k - ℓ - 1))) < 1 :=
            Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
              (by linarith [show (0 : ℝ) < 1 / (2 : ℝ) ^ (k - ℓ - 1) by positivity])
          refine (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr).congr fun n ↦ ?_
          rw [← Real.rpow_natCast _ n, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2)]
          congr 1; ring
        have h2 : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) / (2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
          have hinv := tendsto_pow_atTop_nhds_zero_of_lt_one
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
          simpa [div_eq_mul_inv, one_div, inv_pow] using hinv.const_mul (2 : ℝ)
        simpa using (h1.const_mul C).add h2
      obtain ⟨N₀, hN₀⟩ :=
        (Metric.tendsto_atTop.mp hlim) ((ε / 2) / (2 : ℝ) ^ (ℓ - 1)) (by positivity)
      refine ⟨max k N₀, fun n hn ↦ ?_⟩
      have hkn : k ≤ n := (le_max_left k N₀).trans hn
      have hdist := hN₀ n ((le_max_right k N₀).trans hn)
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hdist
      let L : ℝ := C * (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / (2 : ℝ) ^ (k - ℓ - 1)))
      let R : ℝ := ((1 - ε') / (2 : ℝ) ^ (ℓ - 1)) * (2 : ℝ) ^ n
      let a : ℕ := Nat.ceil L
      let b : ℕ := Nat.floor R
      have hL_eq : L = C * (2 : ℝ) ^ (-((n : ℝ) / (2 : ℝ) ^ (k - ℓ - 1))) * (2 : ℝ) ^ n := by
        dsimp [L]
        rw [mul_assoc, ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_add (by positivity : (0 : ℝ) < 2)]
        congr 2; ring
      have hR_nonneg : 0 ≤ R := by
        dsimp [R]
        have h1m : 0 ≤ 1 - ε' := by linarith
        positivity
      have hsub : Finset.Icc a b ⊆ forcingSpectrum (ZMod 2) n k (2 ^ (k - ℓ)) := by
        intro m hm
        rw [Finset.mem_Icc] at hm
        rw [mem_forcingSpectrum_iff, ZMod.card]
        have hmL : L ≤ (m : ℝ) := (Nat.le_ceil L).trans (Nat.cast_le.mpr hm.1)
        have hmR : (m : ℝ) ≤ R := (Nat.cast_le.mpr hm.2).trans (Nat.floor_le hR_nonneg)
        have hm_le_2n : m ≤ 2 ^ n := by
          have h1 : (1 - ε') / (2 : ℝ) ^ (ℓ - 1) ≤ 1 := by
            rw [div_le_one (by positivity)]
            have : (1 : ℝ) ≤ (2 : ℝ) ^ (ℓ - 1) := one_le_pow₀ (by norm_num)
            linarith
          have hR_le : R ≤ (2 : ℝ) ^ n := by
            dsimp [R]; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ n by positivity]
          exact_mod_cast hmR.trans hR_le
        exact ⟨hm_le_2n, hforce hkn hmL hmR⟩
      have hcard_ge : ((Finset.Icc a b).card : ℝ) ≤
          ((forcingSpectrum (ZMod 2) n k (2 ^ (k - ℓ))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have ha_lt : (a : ℝ) < L + 1 := Nat.ceil_lt_add_one (by positivity)
      have hb_gt : R - 1 < (b : ℝ) := Nat.sub_one_lt_floor R
      have hRL_ge : ((1 - ε) / (2 : ℝ) ^ (ℓ - 1)) * (2 : ℝ) ^ n ≤ R - L - 2 := by
        have hmul := mul_lt_mul_of_pos_right hdist (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)
        have hsimp : (C * (2 : ℝ) ^ (-((n : ℝ) / (2 : ℝ) ^ (k - ℓ - 1))) + (2 : ℝ) / (2 : ℝ) ^ n) *
            (2 : ℝ) ^ n = L + 2 := by
          rw [add_mul, ← hL_eq]; field_simp
        rw [hsimp] at hmul
        dsimp [R, ε'] at *
        have hdiff_eq : ((1 - ε / 2) / (2 : ℝ) ^ (ℓ - 1)) * (2 : ℝ) ^ n -
            ((1 - ε) / (2 : ℝ) ^ (ℓ - 1)) * (2 : ℝ) ^ n =
            ((ε / 2) / (2 : ℝ) ^ (ℓ - 1)) * (2 : ℝ) ^ n := by ring
        linarith
      have hab : a ≤ b := by
        have hpos_lhs : (0 : ℝ) < ((1 - ε) / (2 : ℝ) ^ (ℓ - 1)) * (2 : ℝ) ^ n := by
          have : 0 < 1 - ε := by linarith
          positivity
        have hlt_ab : (a : ℝ) < (b : ℝ) := by linarith
        have hlt_nat : a < b := by exact_mod_cast hlt_ab
        exact Nat.le_of_lt hlt_nat
      have hIcc_card : ((Finset.Icc a b).card : ℝ) = (b : ℝ) + 1 - (a : ℝ) := by
        rw [Nat.card_Icc, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      rw [spectrumDensity_def, ZMod.card, Nat.cast_ofNat,
        le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
      linarith

/-- **Remark after Theorem `induced_power2_flat` (sharpness at $D = 1 / 2^{\ell - 1}$)**:
For $1 \le \ell < k \le n$, taking $S$ to be a full $(n - \ell + 1)$-flat of size $2^{n - \ell + 1}$
avoids $[k, 2^{k - \ell}]$-flats. -/
theorem induced_power2_flat_sharpness {n k ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ < k) (hkn : k ≤ n) :
    ¬ IsForcing (ZMod 2) n (2 ^ (n - ℓ + 1)) k (2 ^ (k - ℓ)) := by
  classical
  obtain ⟨F, hF⟩ :=
    exists_isKFlat_of_le (F := ZMod 2) (n := n) (k := n - ℓ + 1) (by omega : n - ℓ + 1 ≤ n)
  let S : Finset (Fin n → ZMod 2) := flatInter Finset.univ F
  have hScard : S.card = 2 ^ (n - ℓ + 1) := by
    simpa [S, ZMod.card] using card_flatInter_univ_of_isKFlat hF
  rw [not_isForcing_iff]
  refine ⟨S, hScard, fun H hH hcard ↦ ?_⟩
  have hinter_eq : flatInter S H = flatInter Finset.univ (H ⊓ F) := by
    ext x; simp [S, AffineSubspace.mem_inf_iff, and_comm]
  rw [hinter_eq] at hcard
  have hne : (H ⊓ F) ≠ ⊥ := by
    intro hbot
    rw [hbot] at hcard
    have hempty : flatInter (Finset.univ : Finset (Fin n → ZMod 2)) ⊥ = ∅ := by
      ext x; simp [AffineSubspace.notMem_bot]
    rw [hempty, Finset.card_empty] at hcard
    exact absurd hcard.symm (by positivity)
  have hdir : (H ⊓ F).direction = H.direction ⊓ F.direction := by
    obtain ⟨x, hx⟩ := (AffineSubspace.nonempty_iff_ne_bot _).mpr hne
    ext v
    rw [Submodule.mem_inf, ← AffineSubspace.vadd_mem_iff_mem_direction v hx,
      ← AffineSubspace.vadd_mem_iff_mem_direction v hx.1,
      ← AffineSubspace.vadd_mem_iff_mem_direction v hx.2]
    rfl
  have hdim_inf : k - ℓ + 1 ≤ Module.finrank (ZMod 2) (H ⊓ F).direction := by
    rw [hdir]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq H.direction F.direction
    have hsup_le : Module.finrank (ZMod 2) ↥(H.direction ⊔ F.direction) ≤ n :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun (ZMod 2))
    rw [hH.finrank_direction, hF.finrank_direction] at hsup
    omega
  have hinf_flat : IsKFlat (ZMod 2) (Module.finrank (ZMod 2) (H ⊓ F).direction) (H ⊓ F) :=
    isKFlat_iff.mpr ⟨hne, rfl⟩
  have hinf_card : (flatInter Finset.univ (H ⊓ F)).card =
      2 ^ Module.finrank (ZMod 2) (H ⊓ F).direction := by
    simpa [ZMod.card] using card_flatInter_univ_of_isKFlat hinf_flat
  rw [hinf_card] at hcard
  have hpow_lt : 2 ^ (k - ℓ) < 2 ^ Module.finrank (ZMod 2) (H ⊓ F).direction :=
    Nat.pow_lt_pow_right (by omega) (by omega)
  omega

/-- **Resolved $\ell = 1$ case of Conjecture 1.11 (`maincon`, `main.tex`, lines 207, 227–229)**:
for every $k \ge 2$, $\lim_{n \to \infty} \rho(n; k, 2^{k - 1}) = 1$. -/
theorem forcingSpectrumDensityConjecture_two_pow_pred {k : ℕ} (hk : 2 ≤ k) :
    forcingSpectrumDensityConjecture k (2 ^ (k - 1)) := by
  rw [forcingSpectrumDensityConjecture_iff, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ :=
    (two_pow_sub_flat (by omega : 1 ≤ 1) (by omega : 1 < k)).2 (ε / 2) (by linarith)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hge := hN n hn
  have hpow1 : (2 : ℝ) ^ (1 - 1) = 1 := by simp
  rw [hpow1, div_one] at hge
  have hle : spectrumDensity (ZMod 2) n k (2 ^ (k - 1)) ≤ 1 :=
    spectrumDensity_le_one_of_one_le Nat.one_le_two_pow
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Papers.arxiv_2305_05632
