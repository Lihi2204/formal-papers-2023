module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doug Hardin, Nathaniel Tenpas, "Universally
   Optimal Periodic Configurations in the Plane", arXiv:2307.15822v4,
   https://arxiv.org/abs/2307.15822, DOI: https://doi.org/10.19086/da.144978. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2307_15822.HermiteInterp

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Topology.Algebra.Polynomial

/-!
# Univariate Chebyshev-PSD Polynomials and Christoffel--Darboux Positivity

Formalizes univariate Chebyshev positive semidefinite (PSD) polynomials, closure under nonnegative
linear combinations and products, discrete orthogonality of Chebyshev polynomials of the second
kind $U_k$, Christoffel--Darboux positivity of partial products at the Chebyshev nodes
$t_{j, m} = \cos(\pi (m - j) / m)$, and the doubled-node Hermite interpolant properties from
Section 2.6 of Hardin and Tenpas, *Universally Optimal Periodic Configurations in the Plane*
(`arXiv:2307.15822v4`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_15822.IsChebyshevPSD`: univariate polynomials expanding with nonnegative
  coefficients in Chebyshev polynomials of the first kind `Polynomial.Chebyshev.T ℝ k`, together
  with closure lemmas (`isChebyshevPSD_T`, `isChebyshevPSD_U`, `isChebyshevPSD_add`,
  `isChebyshevPSD_smul`, `isChebyshevPSD_sum`, `isChebyshevPSD_mul`, `isChebyshevPSD_prod`,
  `isChebyshevPSD_pow`).
* `Papers.arxiv_2307_15822.chebyshevNode`,
  `Papers.arxiv_2307_15822.prod_X_sub_chebyshevNode_eq_U`,
  `Papers.arxiv_2307_15822.prod_chebyshevNode_interior_mem_nonneg_span_U`,
  `Papers.arxiv_2307_15822.isChebyshevPSD_prod_chebyshevNode`: Chebyshev nodes $t_{j, m}$ and
  Christoffel--Darboux positivity of partial products.
* `Papers.arxiv_2307_15822.chebyshevDoubledNodes`,
  `Papers.arxiv_2307_15822.isChebyshevPSD_partialProd_chebyshevDoubledNodes`,
  `Papers.arxiv_2307_15822.isChebyshevPSD_hermiteInterp_chebyshevDoubledNodes`,
  `Papers.arxiv_2307_15822.natDegree_hermiteInterp_chebyshevDoubledNodes_le`,
  `Papers.arxiv_2307_15822.eval_hermiteInterp_chebyshevDoubledNodes_le`,
  `Papers.arxiv_2307_15822.eval_hermiteInterp_chebyshevDoubledNodes_eq`,
  `Papers.arxiv_2307_15822.deriv_eval_hermiteInterp_chebyshevDoubledNodes_eq`: doubled-node
  Chebyshev Hermite interpolants for absolutely monotone functions on $[-1, 1]$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.15822v4`):
* Section 2.6: Chebyshev-$T$ and Chebyshev-$U$ positivity, Christoffel--Darboux
  positivity of partial products at $t_{j, m} = \cos(\pi (m - j) / m)$, and doubled-node Hermite
  interpolants for absolutely monotone functions on $[-1, 1]$.

## Formalization Notes

In `main.tex` (`arXiv:2307.15822v4`):
* Section 2.6: line 796 writes $t_{j,m} := \cos(\pi (p-j)/m)$ with $p$ in
  place of $m$; line 799 states that $U_k$ are monic orthogonal polynomials with respect to
  $(1 - t^2)\,dt$ (whereas $\mathrm{lc}(U_k) = 2^k$, so $\prod_{\ell=1}^{m-1} (t - t_{\ell,m}) =
  2^{-(m-1)} U_{m-1}(t)$, with continuous weight $\sqrt{1 - t^2}\,dt$); line 807 states that
  $t_{1,m}, \dots, t_{m-1,m}$ are roots of $U_m$ and $\prod_{\ell=0}^j (t - t_{\ell,m})$ expands
  in $U_0, \dots, U_j$ for $1 \le j \le m - 2$ (they are the roots of $U_{m-1}$, the degree-$j$
  interior product $\prod_{\ell=1}^j (t - t_{\ell,m})$ expands nonnegatively in $U_0, \dots, U_j$,
  and $\prod_{\ell=0}^j (t - t_{\ell,m}) = (t + 1)\prod_{\ell=1}^j (t - t_{\ell,m})$ is
  Chebyshev-PSD).
-/

@[expose] public section

namespace Papers.arxiv_2307_15822

open Finset Polynomial
open scoped Polynomial

section ChebyshevPSD

/-- A univariate real polynomial is Chebyshev-PSD if it is a nonnegative linear combination of
Chebyshev polynomials of the first kind `T ℝ k`. -/
def IsChebyshevPSD (p : Polynomial ℝ) : Prop :=
  ∃ (N : ℕ) (c : Fin (N + 1) → ℝ),
    (∀ k, 0 ≤ c k) ∧ p = ∑ k : Fin (N + 1), Polynomial.C (c k) * Polynomial.Chebyshev.T ℝ k

/-- Definitional characterization of `IsChebyshevPSD`. -/
theorem isChebyshevPSD_def (p : Polynomial ℝ) :
    IsChebyshevPSD p ↔ ∃ (N : ℕ) (c : Fin (N + 1) → ℝ),
      (∀ k, 0 ≤ c k) ∧
        p = ∑ k : Fin (N + 1), Polynomial.C (c k) * Polynomial.Chebyshev.T ℝ k := Iff.rfl

/-- `0` is Chebyshev-PSD. -/
theorem isChebyshevPSD_zero : IsChebyshevPSD 0 := ⟨0, fun _ ↦ 0, fun _ ↦ le_rfl, by simp⟩

/-- A nonnegative constant polynomial `C a` is Chebyshev-PSD. -/
theorem isChebyshevPSD_C {a : ℝ} (ha : 0 ≤ a) : IsChebyshevPSD (Polynomial.C a) :=
  ⟨0, fun _ ↦ a, fun _ ↦ ha, by simp⟩

/-- `1` is Chebyshev-PSD. -/
theorem isChebyshevPSD_one : IsChebyshevPSD 1 := by simpa using isChebyshevPSD_C (zero_le_one' ℝ)

/-- Every Chebyshev polynomial `T ℝ k` (`k : ℕ`) is Chebyshev-PSD. -/
theorem isChebyshevPSD_T (k : ℕ) : IsChebyshevPSD (Polynomial.Chebyshev.T ℝ k) :=
  ⟨k, fun i ↦ if i.1 = k then 1 else 0, fun i ↦ by dsimp; split_ifs <;> norm_num, by
    rw [Finset.sum_eq_single (Fin.last k)]
    · simp
    · intro b _ hb; simp [show b.1 ≠ k from fun h ↦ hb (Fin.ext h)]
    · intro h; exact (h (Finset.mem_univ _)).elim⟩

/-- `Polynomial.X` is Chebyshev-PSD. -/
theorem isChebyshevPSD_X : IsChebyshevPSD Polynomial.X := by simpa using isChebyshevPSD_T 1

/-- Sum of two Chebyshev-PSD polynomials is Chebyshev-PSD. -/
theorem isChebyshevPSD_add {p q : Polynomial ℝ} (hp : IsChebyshevPSD p)
    (hq : IsChebyshevPSD q) : IsChebyshevPSD (p + q) := by
  rcases hp with ⟨N₁, c₁, hc₁, rfl⟩; rcases hq with ⟨N₂, c₂, hc₂, rfl⟩
  let N := max N₁ N₂
  let d (M : ℕ) (c : Fin (M + 1) → ℝ) (k : ℕ) : ℝ :=
    if h : k ≤ M then c ⟨k, Nat.lt_succ_of_le h⟩ else 0
  have hext (M : ℕ) (hMN : M ≤ N) (c : Fin (M + 1) → ℝ) :
      ∑ k : Fin (M + 1), Polynomial.C (c k) * Polynomial.Chebyshev.T ℝ k =
        ∑ k : Fin (N + 1), Polynomial.C (d M c k.1) * Polynomial.Chebyshev.T ℝ k := by
    have hlhs : ∑ k : Fin (M + 1), Polynomial.C (c k) * Polynomial.Chebyshev.T ℝ k =
        ∑ k ∈ Finset.range (M + 1), Polynomial.C (d M c k) * Polynomial.Chebyshev.T ℝ k := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [d, Nat.le_of_lt_succ k.2]
    rw [hlhs, Fin.sum_univ_eq_sum_range
      (fun k ↦ Polynomial.C (d M c k) * Polynomial.Chebyshev.T ℝ k)]
    exact Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hMN)) fun k _ hkn ↦ by
      simp [d, show ¬ (k ≤ M) from fun h ↦ hkn (Finset.mem_range.mpr (Nat.lt_succ_of_le h))]
  refine ⟨N, fun k ↦ d N₁ c₁ k.1 + d N₂ c₂ k.1, fun k ↦ add_nonneg
    (by dsimp [d]; split_ifs; exacts [hc₁ _, le_rfl])
    (by dsimp [d]; split_ifs; exacts [hc₂ _, le_rfl]), ?_⟩
  rw [hext N₁ (le_max_left _ _) c₁, hext N₂ (le_max_right _ _) c₂, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [map_add, add_mul]

/-- Nonnegative scalar multiple of a Chebyshev-PSD polynomial is Chebyshev-PSD. -/
theorem isChebyshevPSD_smul {a : ℝ} (ha : 0 ≤ a) {p : Polynomial ℝ} (hp : IsChebyshevPSD p) :
    IsChebyshevPSD (a • p) := by
  rcases hp with ⟨N, c, hc, rfl⟩
  refine ⟨N, fun k ↦ a * c k, fun k ↦ mul_nonneg ha (hc k), ?_⟩
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [Algebra.smul_def, Polynomial.algebraMap_eq, ← mul_assoc, ← map_mul]

/-- Finite sum of Chebyshev-PSD polynomials is Chebyshev-PSD. -/
theorem isChebyshevPSD_sum {ι : Type*} (s : Finset ι) {f : ι → Polynomial ℝ}
    (hf : ∀ i ∈ s, IsChebyshevPSD (f i)) : IsChebyshevPSD (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isChebyshevPSD_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact isChebyshevPSD_add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Product of two Chebyshev-PSD polynomials is Chebyshev-PSD. -/
theorem isChebyshevPSD_mul {p q : Polynomial ℝ} (hp : IsChebyshevPSD p)
    (hq : IsChebyshevPSD q) : IsChebyshevPSD (p * q) := by
  have hT_mul : ∀ j k : ℕ,
      IsChebyshevPSD (Polynomial.Chebyshev.T ℝ j * Polynomial.Chebyshev.T ℝ k) := fun j k ↦ by
    have h := Polynomial.Chebyshev.T_mul_T ℝ j k
    have heq : Polynomial.Chebyshev.T ℝ j * Polynomial.Chebyshev.T ℝ k =
        (1 / 2 : ℝ) • (Polynomial.Chebyshev.T ℝ (j + k : ℕ) +
          Polynomial.Chebyshev.T ℝ ((j : ℤ) - (k : ℤ)).natAbs) := by
      rw [Polynomial.Chebyshev.T_natAbs, Algebra.smul_def, Polynomial.algebraMap_eq,
        show (j + k : ℕ) = ((j : ℤ) + k) by push_cast; rfl, ← h]
      calc Polynomial.Chebyshev.T ℝ j * Polynomial.Chebyshev.T ℝ k
        _ = (Polynomial.C (1 / 2 : ℝ) * Polynomial.C 2) *
              (Polynomial.Chebyshev.T ℝ j * Polynomial.Chebyshev.T ℝ k) := by
            rw [← map_mul]; norm_num
        _ = Polynomial.C (1 / 2 : ℝ) *
              (2 * Polynomial.Chebyshev.T ℝ j * Polynomial.Chebyshev.T ℝ k) := by
            rw [C_ofNat]; ring
    rw [heq]; exact isChebyshevPSD_smul (by norm_num)
      (isChebyshevPSD_add (isChebyshevPSD_T _) (isChebyshevPSD_T _))
  rcases hp with ⟨N₁, c₁, hc₁, rfl⟩; rcases hq with ⟨N₂, c₂, hc₂, rfl⟩
  rw [Finset.sum_mul]; refine isChebyshevPSD_sum _ fun j _ ↦ ?_
  rw [Finset.mul_sum]; refine isChebyshevPSD_sum _ fun k _ ↦ ?_
  have hmul : (Polynomial.C (c₁ j) * Polynomial.Chebyshev.T ℝ j) *
      (Polynomial.C (c₂ k) * Polynomial.Chebyshev.T ℝ k) =
      (c₁ j * c₂ k) • (Polynomial.Chebyshev.T ℝ j * Polynomial.Chebyshev.T ℝ k) := by
    rw [Algebra.smul_def, Polynomial.algebraMap_eq, map_mul]; ring
  rw [hmul]; exact isChebyshevPSD_smul (mul_nonneg (hc₁ j) (hc₂ k)) (hT_mul j k)

/-- Finite product of Chebyshev-PSD polynomials is Chebyshev-PSD. -/
theorem isChebyshevPSD_prod {ι : Type*} (s : Finset ι) {f : ι → Polynomial ℝ}
    (hf : ∀ i ∈ s, IsChebyshevPSD (f i)) : IsChebyshevPSD (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isChebyshevPSD_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact isChebyshevPSD_mul (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Every power of a Chebyshev-PSD polynomial is Chebyshev-PSD. -/
theorem isChebyshevPSD_pow {p : Polynomial ℝ} (hp : IsChebyshevPSD p) (n : ℕ) :
    IsChebyshevPSD (p ^ n) := by
  induction n with
  | zero => simpa using isChebyshevPSD_one
  | succ _ ih => rw [pow_succ]; exact isChebyshevPSD_mul ih hp

/-- Every Chebyshev polynomial of the second kind `U ℝ k` (`k : ℕ`) is Chebyshev-PSD. -/
theorem isChebyshevPSD_U (k : ℕ) : IsChebyshevPSD (Polynomial.Chebyshev.U ℝ k) := by
  induction k using Nat.twoStepInduction with
  | zero => simpa using isChebyshevPSD_one
  | one =>
    have h2 : (2 : Polynomial ℝ) * Polynomial.X = (2 : ℝ) • Polynomial.X := by
      rw [Algebra.smul_def, Polynomial.algebraMap_eq, C_ofNat]
    rw [Nat.cast_one, Polynomial.Chebyshev.U_one, h2]
    exact isChebyshevPSD_smul (by norm_num) isChebyshevPSD_X
  | more k ih₀ _ =>
    push_cast; rw [Polynomial.Chebyshev.U_eq_two_mul_T_add_U]
    refine isChebyshevPSD_add ?_ ih₀
    have h2 : (2 : Polynomial ℝ) * Polynomial.Chebyshev.T ℝ ((k : ℤ) + 2) =
        (2 : ℝ) • Polynomial.Chebyshev.T ℝ (k + 2 : ℕ) := by
      rw [Algebra.smul_def, Polynomial.algebraMap_eq, C_ofNat]; push_cast; rfl
    rw [h2]; exact isChebyshevPSD_smul (by norm_num) (isChebyshevPSD_T (k + 2))

/-- `X + 1` is Chebyshev-PSD. -/
theorem isChebyshevPSD_X_add_one : IsChebyshevPSD (Polynomial.X + 1) :=
  isChebyshevPSD_add isChebyshevPSD_X isChebyshevPSD_one

end ChebyshevPSD

section ChristoffelDarbouxPositivity

/-- The Chebyshev node `t_{j, m} = cos (π * (m - j) / m)` for `j ≤ m`, `m ≥ 1`. -/
noncomputable def chebyshevNode (m j : ℕ) : ℝ :=
  Real.cos (Real.pi * ((m : ℝ) - j) / m)

/-- Definitional unfolding of `chebyshevNode`. -/
theorem chebyshevNode_def (m j : ℕ) :
    chebyshevNode m j = Real.cos (Real.pi * ((m : ℝ) - j) / m) := rfl

/-- At `j = 0`, `chebyshevNode m 0 = -1` for `m ≥ 1`. -/
theorem chebyshevNode_zero {m : ℕ} (hm : 1 ≤ m) : chebyshevNode m 0 = -1 := by
  simp [chebyshevNode, show (m : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (by omega)]

/-- At `j = m`, `chebyshevNode m m = 1`. -/
theorem chebyshevNode_self (m : ℕ) : chebyshevNode m m = 1 := by simp [chebyshevNode]

/-- Every Chebyshev node `chebyshevNode m j` lies in `[-1, 1]`. -/
theorem chebyshevNode_mem_Icc (m j : ℕ) : chebyshevNode m j ∈ Set.Icc (-1) 1 :=
  Real.cos_mem_Icc _

/-- Strict monotonicity of `j ↦ chebyshevNode m j` on `{0, ..., m}` for `m ≥ 1`. -/
theorem chebyshevNode_strictMono {m : ℕ} (hm : 1 ≤ m) :
    StrictMonoOn (fun j : ℕ ↦ chebyshevNode m j) (Set.Iic m) := by
  intro i _ j hj hij
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hj_le : (j : ℝ) ≤ m := Nat.cast_le.mpr hj
  have hij_lt : (i : ℝ) < j := Nat.cast_lt.mpr hij
  exact Real.cos_lt_cos_of_nonneg_of_le_pi
    (div_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hj_le)) hm_pos.le)
    (by rw [div_le_iff₀ hm_pos]; nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) i]) (by gcongr)

/-- Every interior Chebyshev node `chebyshevNode m l` (`1 ≤ l < m`) is a root of `U ℝ (m - 1)`. -/
theorem eval_U_chebyshevNode_eq_zero {m l : ℕ} (hm : 1 ≤ m) (hl₁ : 1 ≤ l) (hl₂ : l < m) :
    (Polynomial.Chebyshev.U ℝ ((m - 1 : ℕ) : ℤ)).eval (chebyshevNode m l) = 0 := by
  let θ := Real.pi * ((m : ℝ) - l) / m
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hθ_pos : 0 < θ := div_pos (mul_pos Real.pi_pos (sub_pos.mpr (Nat.cast_lt.mpr hl₂))) hm_pos
  have hθ_lt : θ < Real.pi := by
    rw [show θ = Real.pi * ((m : ℝ) - l) / m from rfl, div_lt_iff₀ hm_pos]
    have : (0 : ℝ) < l := Nat.cast_pos.mpr (by omega); nlinarith [Real.pi_pos]
  have hU := Polynomial.Chebyshev.U_real_cos θ ((m - 1 : ℕ) : ℤ)
  have hsin0 : Real.sin (((((m - 1 : ℕ) : ℤ) : ℝ) + 1) * θ) = 0 := by
    have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = m := by rw [Nat.cast_sub hm, Nat.cast_one, sub_add_cancel]
    have harg : ((((m - 1 : ℕ) : ℤ) : ℝ) + 1) * θ = ((m - l : ℕ) : ℝ) * Real.pi := by
      rw [Int.cast_natCast, hm1, Nat.cast_sub (le_of_lt hl₂)]; dsimp [θ]; field_simp [hm_pos.ne']
    rw [harg]; exact Real.sin_nat_mul_pi (m - l)
  rw [hsin0] at hU
  exact (mul_eq_zero.mp hU).resolve_right (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt).ne'

/-- Explicit identification `∏_{l=1}^{m-1} (X - C t_{l,m}) = C (2 ^ (m - 1))⁻¹ * U ℝ (m - 1)`. -/
theorem prod_X_sub_chebyshevNode_eq_U {m : ℕ} (hm : 1 ≤ m) :
    ∏ l : Fin (m - 1), (Polynomial.X - Polynomial.C (chebyshevNode m (l.1 + 1))) =
      Polynomial.C ((2 : ℝ) ^ (m - 1))⁻¹ * Polynomial.Chebyshev.U ℝ ((m - 1 : ℕ) : ℤ) := by
  let P := ∏ l : Fin (m - 1), (Polynomial.X - Polynomial.C (chebyshevNode m (l.1 + 1)))
  let Q := Polynomial.C ((2 : ℝ) ^ (m - 1))⁻¹ * Polynomial.Chebyshev.U ℝ ((m - 1 : ℕ) : ℤ)
  have h2 : ((2 : ℝ) ^ (m - 1))⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  have hQ_lc : Q.leadingCoeff = 1 := by
    rw [leadingCoeff_mul' (by
        rw [leadingCoeff_C, Polynomial.Chebyshev.leadingCoeff_U_natCast]; positivity),
      leadingCoeff_C, Polynomial.Chebyshev.leadingCoeff_U_natCast, inv_mul_cancel₀ (by positivity)]
  have hQ_ne : Q ≠ 0 := fun h ↦ by simp [h] at hQ_lc
  have hP_monic : P.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hP_deg : P.natDegree = m - 1 := by
    dsimp [P]; rw [natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)]; simp
  have h_dvd : P ∣ Q := Finset.prod_dvd_of_coprime
    (fun a _ b _ hab ↦ pairwise_coprime_X_sub_C Function.injective_id fun heq ↦ hab <| Fin.ext <| by
      have hsm := (chebyshevNode_strictMono hm).injOn
        (show a.1 + 1 ≤ m by omega) (show b.1 + 1 ≤ m by omega) heq
      omega)
    fun l _ ↦ by
      rw [dvd_iff_isRoot, IsRoot.def, eval_mul, eval_C,
        eval_U_chebyshevNode_eq_zero hm (by omega) (by omega), mul_zero]
  rcases h_dvd with ⟨R, hQR⟩
  have hR_ne : R ≠ 0 := fun h ↦ hQ_ne (by rw [hQR, h, mul_zero])
  have hR_deg : R.natDegree = 0 := by
    have hdeg := congrArg natDegree hQR
    rw [natDegree_mul hP_monic.ne_zero hR_ne, natDegree_C_mul h2,
      Polynomial.Chebyshev.natDegree_U_natCast, hP_deg] at hdeg; omega
  have hR_lc : R.leadingCoeff = 1 := by
    have hlc : Q.leadingCoeff = (P * R).leadingCoeff := congrArg leadingCoeff hQR
    have hmul_lc : (P * R).leadingCoeff = P.leadingCoeff * R.leadingCoeff := leadingCoeff_mul P R
    rw [hmul_lc, hP_monic.leadingCoeff, one_mul, hQ_lc] at hlc; exact hlc.symm
  have hR_one : R = 1 := by
    have h0 := eq_C_of_natDegree_eq_zero hR_deg
    have hlc0 : R.coeff 0 = 1 := by rw [← hR_lc, leadingCoeff, hR_deg]
    rw [h0, hlc0, map_one]
  change P = Q; rw [hQR, hR_one, mul_one]

private def dInner {n : ℕ} (r w : Fin n → ℝ) (f g : Polynomial ℝ) : ℝ :=
  ∑ l : Fin n, w l * f.eval (r l) * g.eval (r l)

private lemma dInner_symm {n : ℕ} (r w : Fin n → ℝ) (f g : Polynomial ℝ) :
    dInner r w f g = dInner r w g f := Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dInner_sum_right {n : ℕ} {ι : Type*} (s : Finset ι) (r w : Fin n → ℝ)
    (f : Polynomial ℝ) (g : ι → Polynomial ℝ) :
    dInner r w f (∑ i ∈ s, g i) = ∑ i ∈ s, dInner r w f (g i) := by
  simp only [dInner, eval_finsetSum, Finset.mul_sum]; exact Finset.sum_comm

private lemma dInner_C_mul_right {n : ℕ} (r w : Fin n → ℝ) (a : ℝ) (f g : Polynomial ℝ) :
    dInner r w f (Polynomial.C a * g) = a * dInner r w f g := by
  simp only [dInner, eval_mul, eval_C, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dInner_sub_right {n : ℕ} (r w : Fin n → ℝ) (f g h : Polynomial ℝ) :
    dInner r w f (g - h) = dInner r w f g - dInner r w f h := by
  simp only [dInner, eval_sub, mul_sub, Finset.sum_sub_distrib]

private lemma dInner_X_mul_comm {n : ℕ} (r w : Fin n → ℝ) (f g : Polynomial ℝ) :
    dInner r w (Polynomial.X * f) g = dInner r w f (Polynomial.X * g) := by
  simp only [dInner, eval_mul, eval_X]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dInner_self_pos {n : ℕ} (r : Fin n → ℝ) (hr : StrictMono r) (w : Fin n → ℝ)
    (hw : ∀ l, 0 < w l) {q : Polynomial ℝ} (hq0 : q ≠ 0) (hq_deg : q.natDegree < n) :
    0 < dInner r w q q := by
  have hnonneg : ∀ l : Fin n, 0 ≤ w l * q.eval (r l) * q.eval (r l) := fun l ↦ by
    rw [mul_assoc]; exact mul_nonneg (hw l).le (mul_self_nonneg _)
  have hne0 : ∃ l : Fin n, q.eval (r l) ≠ 0 := by
    by_contra! hzero
    exact hq0 (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero q hr.injective hzero
      (by simpa using hq_deg))
  obtain ⟨l₀, hl₀⟩ := hne0
  exact Finset.sum_pos' (fun l _ ↦ hnonneg l)
    ⟨l₀, Finset.mem_univ l₀, by rw [mul_assoc]; exact mul_pos (hw l₀) (mul_self_pos.mpr hl₀)⟩

private lemma exists_span_of_natDegree_le {d : ℕ} (p : ℕ → Polynomial ℝ)
    (hdeg : ∀ k ≤ d, (p k).natDegree = k) (hlc : ∀ k ≤ d, (p k).leadingCoeff ≠ 0) :
    ∀ {m : ℕ}, m ≤ d → ∀ {q : Polynomial ℝ}, q.natDegree ≤ m →
      ∃ a : Fin (m + 1) → ℝ, q = ∑ k : Fin (m + 1), Polynomial.C (a k) * p k.1
  | 0, hm, q, hq => by
    have hp0 : p 0 = Polynomial.C ((p 0).coeff 0) := eq_C_of_natDegree_eq_zero (hdeg 0 hm)
    have hp0_lc : (p 0).coeff 0 = (p 0).leadingCoeff := by rw [leadingCoeff, hdeg 0 hm]
    refine ⟨fun _ ↦ q.coeff 0 / (p 0).leadingCoeff, ?_⟩
    rw [Fin.sum_univ_one, Fin.val_zero]; nth_rw 2 [hp0]
    rw [hp0_lc, ← map_mul, div_mul_cancel₀ _ (hlc 0 hm),
      ← eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hq)]
  | m + 1, hm, q, hq => by
    let α := q.coeff (m + 1) / (p (m + 1)).leadingCoeff
    let q' := q - Polynomial.C α * p (m + 1)
    have hq'_deg : q'.natDegree ≤ m := natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      rw [coeff_sub, coeff_C_mul]
      rcases eq_or_ne k (m + 1) with rfl | _
      · have hplc : (p (m + 1)).coeff (m + 1) = (p (m + 1)).leadingCoeff := by
          rw [leadingCoeff, hdeg (m + 1) hm]
        rw [hplc]; dsimp [α]; rw [div_mul_cancel₀ _ (hlc (m + 1) hm), sub_self]
      · have hk_gt : m + 1 < k := by omega
        rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hk_gt),
          coeff_eq_zero_of_natDegree_lt ((hdeg (m + 1) hm).symm ▸ hk_gt), mul_zero, sub_zero]
    obtain ⟨a, ha⟩ := exists_span_of_natDegree_le p hdeg hlc (Nat.le_of_succ_le hm) hq'_deg
    refine ⟨Fin.snoc (α := fun _ ↦ ℝ) a α, ?_⟩
    rw [Fin.sum_univ_castSucc, Fin.snoc_last, Fin.val_last]
    have hpre : ∑ i : Fin (m + 1),
        Polynomial.C (Fin.snoc (α := fun _ ↦ ℝ) a α i.castSucc) * p i.castSucc.1 = q' := by
      simp_rw [Fin.snoc_castSucc]; exact ha.symm
    rw [hpre]; simp [q']

private lemma dInner_eq_zero_of_orthog_lt {n : ℕ} (r w : Fin n → ℝ) (p : ℕ → Polynomial ℝ)
    (hdeg : ∀ k < n, (p k).natDegree = k) (hlc : ∀ k < n, 0 < (p k).leadingCoeff)
    (horth : ∀ j < n, ∀ k < n, j ≠ k → dInner r w (p j) (p k) = 0)
    {k : ℕ} (hk : k < n) {h : Polynomial ℝ} (hh : h.natDegree < k) :
    dInner r w (p k) h = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨a, ha⟩ := exists_span_of_natDegree_le p (fun i hi ↦ hdeg i (by omega))
    (fun i hi ↦ (hlc i (by omega)).ne') (le_refl m) (Nat.le_of_lt_succ hh)
  rw [ha, dInner_sum_right]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [dInner_C_mul_right, horth (m + 1) hk i.1 (by omega) (by omega), mul_zero]

private lemma expand_in_orthog_basis {n : ℕ} (r : Fin n → ℝ) (hr : StrictMono r)
    (w : Fin n → ℝ) (hw : ∀ l, 0 < w l) (p : ℕ → Polynomial ℝ)
    (hdeg : ∀ k < n, (p k).natDegree = k) (hlc : ∀ k < n, 0 < (p k).leadingCoeff)
    (horth : ∀ j < n, ∀ k < n, j ≠ k → dInner r w (p j) (p k) = 0)
    {d : ℕ} (hd : d < n) {q : Polynomial ℝ} (hq : q.natDegree ≤ d) :
    q = ∑ i : Fin (d + 1), Polynomial.C (dInner r w q (p i.1) / dInner r w (p i.1) (p i.1)) *
      p i.1 := by
  let c : Fin (d + 1) → ℝ := fun i ↦ dInner r w q (p i.1) / dInner r w (p i.1) (p i.1)
  let R := q - ∑ i : Fin (d + 1), Polynomial.C (c i) * p i.1
  have hR_deg : R.natDegree ≤ d := le_trans (natDegree_sub_le _ _) <| max_le hq <|
    natDegree_sum_le_of_forall_le _ _ fun i _ ↦ le_trans (natDegree_C_mul_le _ _)
      (by rw [hdeg i.1 (by omega)]; exact Nat.le_of_lt_succ i.2)
  have hR_orth : ∀ k : Fin (d + 1), dInner r w R (p k.1) = 0 := fun k ↦ by
    rw [dInner_symm, show R = q - ∑ i : Fin (d + 1), Polynomial.C (c i) * p i.1 from rfl,
      dInner_sub_right, dInner_sum_right, Finset.sum_eq_single k]
    · have hip := dInner_self_pos r hr w hw
        (leadingCoeff_ne_zero.mp (hlc k.1 (by omega)).ne')
        (by rw [hdeg k.1 (by omega)]; omega)
      rw [dInner_C_mul_right, dInner_symm r w (p k.1) q]
      dsimp [c]; rw [div_mul_cancel₀ _ hip.ne', sub_self]
    · intro i _ hik
      rw [dInner_C_mul_right, horth k.1 (by omega) i.1 (by omega) (fun h ↦ hik (Fin.ext h.symm)),
        mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  obtain ⟨a, ha⟩ := exists_span_of_natDegree_le p (fun k hk ↦ hdeg k (by omega))
    (fun k hk ↦ (hlc k (by omega)).ne') le_rfl hR_deg
  have hRR : dInner r w R R = 0 := by
    nth_rw 2 [ha]; rw [dInner_sum_right]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [dInner_C_mul_right, hR_orth k, mul_zero]
  by_contra hne
  exact (dInner_self_pos r hr w hw (sub_ne_zero.mpr hne) (lt_of_le_of_lt hR_deg hd)).ne' hRR

private lemma exists_eval_pos_of_leadingCoeff_pos {p : Polynomial ℝ} (hp : 0 < p.leadingCoeff)
    (M : ℝ) : ∃ t > M, 0 < p.eval t := by
  by_cases hk0 : p.natDegree = 0
  · refine ⟨M + 1, lt_add_one M, ?_⟩
    have h0 := hp; rw [leadingCoeff, hk0] at h0
    rw [eq_C_of_natDegree_eq_zero hk0, eval_C]; exact h0
  · let k := p.natDegree
    let B : ℝ := ∑ i ∈ Finset.range k, |p.coeff i|
    let t : ℝ := max 1 (max (M + 1) ((B + 1) / p.leadingCoeff))
    have ht1 : 1 ≤ t := le_max_left _ _
    have htM : M < t :=
      lt_of_lt_of_le (lt_add_one M) (le_trans (le_max_left _ _) (le_max_right _ _))
    have htB : (B + 1) / p.leadingCoeff ≤ t := le_trans (le_max_right _ _) (le_max_right _ _)
    have hsum_le : |∑ i ∈ Finset.range k, p.coeff i * t ^ i| ≤ B * t ^ (k - 1) :=
      le_trans (Finset.abs_sum_le_sum_abs _ _) <| by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i hi ↦ by
          rw [abs_mul, abs_pow, abs_of_nonneg (a := t) (by linarith)]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ ht1 (Nat.le_pred_of_lt (Finset.mem_range.mp hi))) (abs_nonneg _)
    have hp_eq : p.eval t = p.leadingCoeff * t ^ k + ∑ i ∈ Finset.range k, p.coeff i * t ^ i := by
      rw [eval_eq_sum_range, Finset.sum_range_succ, add_comm]; rfl
    have hk1 : k = (k - 1) + 1 := (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hk0)).symm
    have hlt : B < p.leadingCoeff * t :=
      calc B < B + 1 := lt_add_one B
        _ = p.leadingCoeff * ((B + 1) / p.leadingCoeff) := (mul_div_cancel₀ _ hp.ne').symm
        _ ≤ p.leadingCoeff * t := mul_le_mul_of_nonneg_left htB hp.le
    have hmain : B * t ^ (k - 1) < p.leadingCoeff * t ^ k := by
      have hmul := mul_lt_mul_of_pos_right hlt (pow_pos (by linarith : 0 < t) (k - 1))
      rwa [mul_assoc, ← pow_succ', ← hk1] at hmul
    exact ⟨t, htM, by linarith [(abs_le.mp hsum_le).1]⟩

private lemma const_sign_of_ne_zero_on_Icc {Q : Polynomial ℝ} {a b : ℝ} (hab : a ≤ b)
    (hne : ∀ z ∈ Set.Icc a b, Q.eval z ≠ 0) : 0 < Q.eval a * Q.eval b := by
  by_contra! hle
  have hlt := lt_of_le_of_ne hle (mul_ne_zero (hne a ⟨le_rfl, hab⟩) (hne b ⟨hab, le_rfl⟩))
  rcases mul_neg_iff.mp hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨z, hz, hz0⟩ :=
      intermediate_value_Icc' hab (Polynomial.continuous Q).continuousOn ⟨h2.le, h1.le⟩
    exact hne z hz hz0
  · obtain ⟨z, hz, hz0⟩ :=
      intermediate_value_Icc hab (Polynomial.continuous Q).continuousOn ⟨h1.le, h2.le⟩
    exact hne z hz hz0

private lemma eval_last_pos_of_orthog {n : ℕ} (hn : 1 ≤ n) (r : Fin n → ℝ) (hr : StrictMono r)
    (w : Fin n → ℝ) (hw : ∀ l, 0 < w l) (p : ℕ → Polynomial ℝ)
    (hdeg : ∀ k < n, (p k).natDegree = k) (hlc : ∀ k < n, 0 < (p k).leadingCoeff)
    (horth : ∀ j < n, ∀ k < n, j ≠ k → dInner r w (p j) (p k) = 0)
    (k : ℕ) (hk : k < n) : 0 < (p k).eval (r ⟨n - 1, by omega⟩) := by
  let last : Fin n := ⟨n - 1, by omega⟩
  have hk_ne : p k ≠ 0 := fun h0 ↦ by have := hlc k hk; simp [h0] at this
  by_cases hk0 : k = 0
  · subst hk0
    have hp0 := eq_C_of_natDegree_eq_zero (hdeg 0 hk)
    have h0 := hlc 0 hk; rw [leadingCoeff, hdeg 0 hk] at h0
    rw [hp0, eval_C]; exact h0
  · by_contra! hle
    let m₁ : Multiset ℝ := (p k).roots.filter (· < r last)
    have hlt_card_of : ∀ β ∈ (p k).roots, ¬ (β < r last) → m₁.card < k := fun β hβ hnlt ↦ by
      have hle_m : m₁ + {β} ≤ (p k).roots := Multiset.le_iff_count.mpr fun a ↦ by
        by_cases ha : a = β
        · subst ha; simp only [m₁, Multiset.count_add, Multiset.count_filter, hnlt, ↓reduceIte,
            Multiset.count_singleton_self, zero_add]
          exact Nat.succ_le_of_lt (Multiset.count_pos.mpr hβ)
        · simp only [m₁, Multiset.count_add, Multiset.count_filter,
            Multiset.count_eq_zero.mpr (Multiset.mem_singleton.not.mpr ha), add_zero]
          split_ifs <;> omega
      have hcard := Multiset.card_le_card hle_m
      simp only [Multiset.card_add, Multiset.card_singleton] at hcard
      exact lt_of_lt_of_le (lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.succ_le_of_lt
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self m₁.card) (by omega))))
        (le_trans (p k).card_roots' (hdeg k hk).le)
    have hm₁_lt : m₁.card < k := by
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact hlt_card_of (r last) ((mem_roots hk_ne).mpr heq) (lt_irrefl _)
      · obtain ⟨t, ht_gt, ht_pos⟩ := exists_eval_pos_of_leadingCoeff_pos (hlc k hk) (r last)
        obtain ⟨β, hβ_mem, hβ_root⟩ := intermediate_value_Ioo (le_of_lt ht_gt)
          (Polynomial.continuous (p k)).continuousOn ⟨hlt, ht_pos⟩
        exact hlt_card_of β ((mem_roots hk_ne).mpr hβ_root) (not_lt.mpr hβ_mem.1.le)
    let g : Polynomial ℝ := (m₁.map fun a ↦ Polynomial.X - Polynomial.C a).prod
    have hg_monic : g.Monic := monic_multisetProd_X_sub_C m₁
    have hg_deg : g.natDegree = m₁.card := by
      dsimp [g]
      rw [natDegree_multiset_prod_of_monic _ fun f hf ↦ by
        obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hf; exact monic_X_sub_C a]
      simp [Multiset.map_map]
    have hg_last : g.eval (r last) ≠ 0 := by
      dsimp [g]; rw [eval_multiset_prod, Multiset.map_map]
      exact Multiset.prod_ne_zero fun hmem ↦ by
        obtain ⟨α, hα, hαeq⟩ := Multiset.mem_map.mp hmem
        simp only [Function.comp_apply, eval_sub, eval_X, eval_C] at hαeq
        exact sub_ne_zero.mpr (Multiset.mem_filter.mp hα).2.ne' hαeq
    obtain ⟨Q, hQ⟩ := (Multiset.prod_X_sub_C_dvd_iff_le_roots hk_ne m₁).mpr (Multiset.filter_le _ _)
    have hQ_ne : Q ≠ 0 := fun h ↦ hk_ne (by rw [hQ, h, mul_zero])
    have hQ_roots : ∀ x ∈ Q.roots, r last ≤ x := fun x hx ↦ by
      by_contra! hx_lt
      have hroots_eq : (p k).roots = g.roots + Q.roots := by
        have h1 : p k = g * Q := hQ
        rw [h1, roots_mul (mul_ne_zero hg_monic.ne_zero hQ_ne)]
      have hcnt := congrArg (Multiset.count x) hroots_eq
      rw [Multiset.count_add, show g.roots = m₁ from roots_multiset_prod_X_sub_C _,
        show Multiset.count x m₁ = Multiset.count x (p k).roots by simp [m₁, hx_lt]] at hcnt
      have := Multiset.count_pos.mpr hx; omega
    have h_orth_g : dInner r w (p k) g = 0 :=
      dInner_eq_zero_of_orthog_lt r w p hdeg hlc horth hk (by omega)
    have h_nonzero : ∃ l₀ : Fin n, l₀ ≠ last ∧ (p k).eval (r l₀) ≠ 0 := by
      by_contra! hall
      have hroots : ∀ l : Fin n, (p k).eval (r l) = 0 := fun l ↦ by
        by_cases hll : l = last
        · subst hll; by_contra hne0
          have hlt0 : (p k).eval (r last) < 0 := lt_of_le_of_ne hle hne0
          rw [dInner, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last),
            Finset.sum_eq_zero (fun l hl ↦ by
              rw [hall l (Finset.mem_erase.mp hl).1, mul_zero, zero_mul]),
            add_zero] at h_orth_g
          exact mul_ne_zero (mul_ne_zero (hw last).ne' hlt0.ne) hg_last h_orth_g
        · exact hall l hll
      exact hk_ne (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (p k) hr.injective
        hroots (by rw [Fintype.card_fin, hdeg k hk]; exact hk))
    obtain ⟨l₀, hl₀_ne, hl₀_val⟩ := h_nonzero
    have hl₀_lt : r l₀ < r last := hr (Fin.lt_def.mpr (lt_of_le_of_ne (Nat.le_sub_one_of_lt l₀.2)
      fun h ↦ hl₀_ne (Fin.ext h)))
    have hQ_nonneg : ∀ l : Fin n, 0 ≤ Q.eval (r l₀) * (w l * (p k).eval (r l) * g.eval (r l)) := by
      intro l
      have hterm : Q.eval (r l₀) * (w l * (p k).eval (r l) * g.eval (r l)) =
          w l * (g.eval (r l) * g.eval (r l)) * (Q.eval (r l₀) * Q.eval (r l)) := by
        rw [hQ, eval_mul]; ring
      rw [hterm]
      by_cases hll : l = last
      · subst hll
        rcases eq_or_lt_of_le hle with heq | hlt
        · have hev := congrArg (fun f : Polynomial ℝ ↦ f.eval (r last)) hQ
          rw [eval_mul, heq] at hev
          simp [(mul_eq_zero.mp hev.symm).resolve_left hg_last]
        · refine mul_nonneg (mul_nonneg (hw last).le (mul_self_nonneg _))
            (const_sign_of_ne_zero_on_Icc hl₀_lt.le fun z hz h0 ↦ ?_).le
          have hz_eq : z = r last := le_antisymm hz.2 (hQ_roots z ((mem_roots hQ_ne).mpr h0))
          exact hlt.ne (by rw [hQ, eval_mul, ← hz_eq, h0, mul_zero])
      · have hl_lt : r l < r last := hr (Fin.lt_def.mpr (lt_of_le_of_ne (Nat.le_sub_one_of_lt l.2)
          fun h ↦ hll (Fin.ext h)))
        refine mul_nonneg (mul_nonneg (hw l).le (mul_self_nonneg _)) ?_
        rcases le_total (r l₀) (r l) with h0l | hl0
        · exact (const_sign_of_ne_zero_on_Icc h0l fun z hz h0 ↦
            (not_le_of_gt (lt_of_le_of_lt hz.2 hl_lt))
              (hQ_roots z ((mem_roots hQ_ne).mpr h0))).le
        · rw [mul_comm (Q.eval (r l₀))]
          exact (const_sign_of_ne_zero_on_Icc hl0 fun z hz h0 ↦
            (not_le_of_gt (lt_of_le_of_lt hz.2 hl₀_lt))
              (hQ_roots z ((mem_roots hQ_ne).mpr h0))).le
    have hl₀_pos : 0 < Q.eval (r l₀) * (w l₀ * (p k).eval (r l₀) * g.eval (r l₀)) := by
      have hterm : Q.eval (r l₀) * (w l₀ * (p k).eval (r l₀) * g.eval (r l₀)) =
          w l₀ * (g.eval (r l₀) * g.eval (r l₀)) * (Q.eval (r l₀) * Q.eval (r l₀)) := by
        rw [hQ, eval_mul]; ring
      rw [hterm]
      exact mul_pos
        (mul_pos (hw l₀) (mul_self_pos.mpr fun h0 ↦ hl₀_val (by rw [hQ, eval_mul, h0, zero_mul])))
        (mul_self_pos.mpr fun h0 ↦ hl₀_val (by rw [hQ, eval_mul, h0, mul_zero]))
    have hpos := Finset.sum_pos' (fun l _ ↦ hQ_nonneg l) ⟨l₀, Finset.mem_univ l₀, hl₀_pos⟩
    rw [← Finset.mul_sum] at hpos
    change 0 < Q.eval (r l₀) * dInner r w (p k) g at hpos
    rw [h_orth_g, mul_zero] at hpos; exact (lt_self_iff_false _).mp hpos

private lemma christoffel_darboux_orthog {m : ℕ} (r : Fin (m + 1) → ℝ)
    (hr : StrictMono r) (w : Fin (m + 1) → ℝ) (hw : ∀ l, 0 < w l) (p : ℕ → Polynomial ℝ)
    (hdeg : ∀ k < m + 1, (p k).natDegree = k) (hlc : ∀ k < m + 1, 0 < (p k).leadingCoeff)
    (horth : ∀ j < m + 1, ∀ k < m + 1, j ≠ k → dInner r w (p j) (p k) = 0)
    (k : ℕ) (hk : k < m) :
    let s := r (Fin.last m)
    let p' := ∑ i ∈ Finset.range (k + 1),
      Polynomial.C ((p i).eval s / dInner r w (p i) (p i)) * p i
    ∃ A : ℝ, (Polynomial.X - Polynomial.C s) * p' =
      Polynomial.C A * (Polynomial.C ((p k).eval s) * p (k + 1) -
        Polynomial.C ((p (k + 1)).eval s) * p k) := by
  intro s p'
  let ip : ℕ → ℝ := fun i ↦ dInner r w (p i) (p i)
  have hip_pos : ∀ i < m + 1, 0 < ip i := fun i hi ↦
    dInner_self_pos r hr w hw (fun h0 ↦ by have := hlc i hi; simp [h0] at this)
      (by rw [hdeg i hi]; exact hi)
  let A : ℕ → ℝ := fun i ↦ ((p i).leadingCoeff / (p (i + 1)).leadingCoeff) / ip i
  have hcoeff_top : ∀ j < m,
      dInner r w (Polynomial.X * p j) (p (j + 1)) / ip (j + 1) =
        (p j).leadingCoeff / (p (j + 1)).leadingCoeff := fun j hj ↦ by
    have hXj_deg : (Polynomial.X * p j).natDegree ≤ j + 1 :=
      le_trans natDegree_mul_le (by rw [natDegree_X, hdeg j (by omega)]; omega)
    have htop := congrArg (fun f : Polynomial ℝ ↦ f.coeff (j + 1))
      (expand_in_orthog_basis r hr w hw p hdeg hlc horth (d := j + 1) (by omega) hXj_deg)
    rw [finsetSum_coeff, Finset.sum_eq_single (Fin.last (j + 1))] at htop
    · have hX_lhs : (Polynomial.X * p j).coeff (j + 1) = (p j).leadingCoeff := by
        rw [mul_comm, coeff_mul_X, leadingCoeff, hdeg j (by omega)]
      let cj := dInner r w (Polynomial.X * p j) (p (j + 1)) / ip (j + 1)
      have hp_rhs : (Polynomial.C cj * p (j + 1)).coeff (j + 1) =
          cj * (p (j + 1)).leadingCoeff := by
        rw [coeff_C_mul, leadingCoeff, hdeg (j + 1) (by omega)]
      rw [hX_lhs] at htop
      change (p j).leadingCoeff = (Polynomial.C cj * p (j + 1)).coeff (j + 1) at htop
      rw [hp_rhs] at htop; exact eq_div_of_mul_eq (hlc (j + 1) (by omega)).ne' htop.symm
    · intro a _ ha
      exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_C_mul_le _ _)
        (by rw [hdeg a.1 (by omega)]
            exact lt_of_le_of_ne (Nat.le_of_lt_succ a.2) (fun h ↦ ha (Fin.ext h))))
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hrec : ∀ i < m, ∃ b : ℝ,
      Polynomial.X * p i = Polynomial.C (A i * ip i) * p (i + 1) + Polynomial.C b * p i +
        (if i = 0 then 0 else Polynomial.C (A (i - 1) * ip i) * p (i - 1)) := by
    intro i hi
    have hXi_deg : (Polynomial.X * p i).natDegree ≤ i + 1 :=
      le_trans natDegree_mul_le (by rw [natDegree_X, hdeg i (by omega)]; omega)
    have hexp := expand_in_orthog_basis r hr w hw p hdeg hlc horth (d := i + 1) (by omega) hXi_deg
    let coeffX : ℕ → ℝ := fun a ↦ dInner r w (Polynomial.X * p i) (p a) / ip a
    have hcoeff_lt : ∀ a : ℕ, a + 1 < i → coeffX a = 0 := fun a ha ↦ by
      have hXa_deg : (Polynomial.X * p a).natDegree < i :=
        lt_of_le_of_lt natDegree_mul_le (by rw [natDegree_X, hdeg a (by omega)]; omega)
      dsimp [coeffX]
      rw [dInner_X_mul_comm, dInner_eq_zero_of_orthog_lt r w p hdeg hlc horth (by omega) hXa_deg,
        zero_div]
    have hAi_ip : A i * ip i = (p i).leadingCoeff / (p (i + 1)).leadingCoeff := by
      dsimp [A]; exact div_mul_cancel₀ _ (hip_pos i (by omega)).ne'
    refine ⟨coeffX i, ?_⟩
    rw [hexp, hAi_ip]
    rcases i with _ | j
    · rw [Fin.sum_univ_two]; simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, add_zero]
      rw [show dInner r w (Polynomial.X * p 0) (p 1) / dInner r w (p 1) (p 1) =
          (p 0).leadingCoeff / (p 1).leadingCoeff from hcoeff_top 0 hi, add_comm]
    · have hsum_s : ∑ a : Fin (j + 3),
          Polynomial.C (dInner r w (Polynomial.X * p (j + 1)) (p a.1) /
            dInner r w (p a.1) (p a.1)) * p a.1 =
          Polynomial.C (coeffX (j + 2)) * p (j + 2) + Polynomial.C (coeffX (j + 1)) * p (j + 1) +
            Polynomial.C (coeffX j) * p j +
            ∑ a : Fin j, Polynomial.C (coeffX a.1) * p a.1 := by
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        simp [coeffX, ip, Fin.val_castSucc, Fin.val_last]; ring
      change ∑ a : Fin (j + 3),
          Polynomial.C (dInner r w (Polynomial.X * p (j + 1)) (p a.1) /
            dInner r w (p a.1) (p a.1)) * p a.1 = _
      rw [hsum_s, Finset.sum_eq_zero (fun a _ ↦ by
          rw [hcoeff_lt a.1 (by omega), map_zero, zero_mul]), add_zero]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_succ_eq_sub, tsub_zero]
      have hAj : A j * ip (j + 1) = coeffX j := by
        dsimp [A, coeffX]
        rw [dInner_X_mul_comm, dInner_symm r w (p (j + 1)) (Polynomial.X * p j)]
        have hip_j : ip j ≠ 0 := (hip_pos j (by omega)).ne'
        have hip_j1 : ip (j + 1) ≠ 0 := (hip_pos (j + 1) (by omega)).ne'
        calc (((p j).leadingCoeff / (p (j + 1)).leadingCoeff) / ip j) * ip (j + 1)
          _ = (dInner r w (Polynomial.X * p j) (p (j + 1)) / ip (j + 1) / ip j) * ip (j + 1) := by
              rw [hcoeff_top j (by omega)]
          _ = dInner r w (Polynomial.X * p j) (p (j + 1)) / ip j := by field_simp [hip_j, hip_j1]
      rw [← hAj, show coeffX (j + 2) = (p (j + 1)).leadingCoeff / (p (j + 2)).leadingCoeff from
        hcoeff_top (j + 1) hi]
  let F : ℕ → Polynomial ℝ := fun i ↦
    Polynomial.C (A i) * (Polynomial.C ((p i).eval s) * p (i + 1) -
      Polynomial.C ((p (i + 1)).eval s) * p i)
  have hterm : ∀ i ∈ Finset.range (k + 1),
      (Polynomial.X - Polynomial.C s) * (Polynomial.C ((p i).eval s / ip i) * p i) =
        F i - (if i = 0 then 0 else F (i - 1)) := fun i hi ↦ by
    have him : i < m := lt_of_lt_of_le (Finset.mem_range.mp hi) hk
    obtain ⟨b, hXp⟩ := hrec i him
    have hXs : s * (p i).eval s = (A i * ip i) * (p (i + 1)).eval s + b * (p i).eval s +
        (if i = 0 then 0 else (A (i - 1) * ip i) * (p (i - 1)).eval s) := by
      have hev := congrArg (fun f : Polynomial ℝ ↦ f.eval s) hXp
      rcases i with _ | j <;> simpa using hev
    have hip_ne : ip i ≠ 0 := (hip_pos i (by omega)).ne'
    have hstep : (Polynomial.X - Polynomial.C s) * (Polynomial.C ((p i).eval s / ip i) * p i) =
        Polynomial.C ((p i).eval s / ip i) * (Polynomial.X * p i) -
          Polynomial.C ((s * (p i).eval s) / ip i) * p i := by
      rw [sub_mul, mul_left_comm Polynomial.X, ← mul_assoc (Polynomial.C s),
        ← Polynomial.C.map_mul]; congr 3; ring
    rw [hstep, hXp, hXs]
    rcases i with _ | j
    · simp only [↓reduceIte, add_zero, F]
      have h1 : Polynomial.C ((p 0).eval s / ip 0) * Polynomial.C (A 0 * ip 0) =
          Polynomial.C (A 0) * Polynomial.C ((p 0).eval s) := by
        rw [← Polynomial.C.map_mul, ← Polynomial.C.map_mul]; congr 1; field_simp [hip_ne]
      have h2 : Polynomial.C ((A 0 * ip 0 * (p 1).eval s + b * (p 0).eval s) / ip 0) =
          Polynomial.C (A 0) * Polynomial.C ((p 1).eval s) +
            Polynomial.C ((p 0).eval s / ip 0) * Polynomial.C b := by
        rw [← Polynomial.C.map_mul, ← Polynomial.C.map_mul, ← Polynomial.C.map_add]
        congr 1; field_simp [hip_ne]
      rw [mul_add, ← mul_assoc, ← mul_assoc, h1, h2]; ring
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_succ_eq_sub, tsub_zero, F]
      have h1 : Polynomial.C ((p (j + 1)).eval s / ip (j + 1)) *
          Polynomial.C (A (j + 1) * ip (j + 1)) =
          Polynomial.C (A (j + 1)) * Polynomial.C ((p (j + 1)).eval s) := by
        rw [← Polynomial.C.map_mul, ← Polynomial.C.map_mul]; congr 1; field_simp [hip_ne]
      have h2 : Polynomial.C ((p (j + 1)).eval s / ip (j + 1)) *
          Polynomial.C (A j * ip (j + 1)) =
          Polynomial.C (A j) * Polynomial.C ((p (j + 1)).eval s) := by
        rw [← Polynomial.C.map_mul, ← Polynomial.C.map_mul]; congr 1; field_simp [hip_ne]
      have h3 : Polynomial.C ((A (j + 1) * ip (j + 1) * (p (j + 2)).eval s +
          b * (p (j + 1)).eval s + A j * ip (j + 1) * (p j).eval s) / ip (j + 1)) =
          Polynomial.C (A (j + 1)) * Polynomial.C ((p (j + 2)).eval s) +
            Polynomial.C ((p (j + 1)).eval s / ip (j + 1)) * Polynomial.C b +
            Polynomial.C (A j) * Polynomial.C ((p j).eval s) := by
        simp only [← Polynomial.C.map_mul, ← Polynomial.C.map_add]; congr 1; field_simp [hip_ne]
      rw [mul_add, mul_add]
      simp only [← mul_assoc]
      rw [h1, h2, h3]; ring
  refine ⟨A k, ?_⟩
  change (Polynomial.X - Polynomial.C s) *
      ∑ i ∈ Finset.range (k + 1), Polynomial.C ((p i).eval s / ip i) * p i = _
  rw [Finset.mul_sum, Finset.sum_congr rfl hterm]
  clear hterm hrec
  induction k with
  | zero => simp [F]
  | succ k ih => rw [Finset.sum_range_succ, ih (Nat.lt_of_succ_lt hk)]; simp [F]

private lemma prod_X_sub_C_mem_nonneg_span_of_discrete_orthog :
    ∀ (n : ℕ), 1 ≤ n →
      ∀ (r : Fin n → ℝ), StrictMono r →
        ∀ (w : Fin n → ℝ), (∀ l, 0 < w l) →
          ∀ (p : ℕ → Polynomial ℝ),
            (∀ k < n, (p k).natDegree = k) →
            (∀ k < n, 0 < (p k).leadingCoeff) →
            (∀ j < n, ∀ k < n, j ≠ k → dInner r w (p j) (p k) = 0) →
            ∀ (j : ℕ) (hj : j < n),
              ∃ c : Fin (j + 1) → ℝ, (∀ i, 0 ≤ c i) ∧
                ∏ l : Fin j, (Polynomial.X - Polynomial.C (r ⟨l.1, Nat.lt_trans l.2 hj⟩)) =
                  ∑ i : Fin (j + 1), Polynomial.C (c i) * p i.1 := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ m ih =>
    intro _ r hr w hw p hdeg hlc horth j hj
    rcases eq_or_ne j 0 with rfl | hj0
    · refine ⟨fun _ ↦ ((p 0).leadingCoeff)⁻¹, fun _ ↦ inv_nonneg.mpr (hlc 0 hj).le, ?_⟩
      have hp0 : p 0 = Polynomial.C ((p 0).coeff 0) := eq_C_of_natDegree_eq_zero (hdeg 0 hj)
      have hp0_lc : (p 0).coeff 0 = (p 0).leadingCoeff := by rw [leadingCoeff, hdeg 0 hj]
      rw [Fin.sum_univ_one, Fin.val_zero]
      change ∏ l : Fin 0, _ = Polynomial.C ((p 0).leadingCoeff)⁻¹ * p 0
      nth_rw 2 [hp0]
      rw [hp0_lc, ← Polynomial.C.map_mul, inv_mul_cancel₀ (hlc 0 hj).ne', map_one,
        Finset.prod_eq_one]
      intro l; exact Fin.elim0 l
    · by_cases hjm : j = m
      · subst hjm
        let Q := ∏ l : Fin j, (Polynomial.X - Polynomial.C (r ⟨l.1, Nat.lt_succ_of_lt l.2⟩))
        have hQ_deg : Q.natDegree ≤ j := by
          dsimp [Q]; rw [natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)]; simp
        have hexp := expand_in_orthog_basis r hr w hw p hdeg hlc horth
          (d := j) (Nat.lt_succ_self j) hQ_deg
        let last : Fin (j + 1) := Fin.last j
        have hQ_eval : ∀ l : Fin (j + 1), l ≠ last → Q.eval (r l) = 0 := fun l hl ↦ by
          have hlm : l.1 < j := lt_of_le_of_ne (Nat.le_of_lt_succ l.2) (fun h ↦ hl (Fin.ext h))
          dsimp [Q]; rw [eval_prod]
          exact Finset.prod_eq_zero (Finset.mem_univ (⟨l.1, hlm⟩ : Fin j)) (by simp)
        have hQ_last_pos : 0 < Q.eval (r last) := by
          dsimp [Q]; rw [eval_prod]
          exact Finset.prod_pos fun l _ ↦ by
            rw [eval_sub, eval_X, eval_C]
            exact sub_pos.mpr (hr (show (⟨l.1, Nat.lt_succ_of_lt l.2⟩ : Fin (j + 1)) < last
              from l.2))
        have hip_pos : ∀ i : Fin (j + 1), 0 < dInner r w (p i.1) (p i.1) := fun i ↦
          dInner_self_pos r hr w hw (fun h0 ↦ by have := hlc i.1 i.2; simp [h0] at this)
            (by rw [hdeg i.1 i.2]; exact i.2)
        have hp_last_pos : ∀ i : Fin (j + 1), 0 < (p i.1).eval (r last) := fun i ↦
          eval_last_pos_of_orthog (Nat.succ_le_succ (Nat.zero_le j)) r hr w hw p hdeg hlc horth
            i.1 i.2
        refine ⟨fun i ↦ dInner r w Q (p i.1) / dInner r w (p i.1) (p i.1), fun i ↦ ?_, hexp⟩
        simp only [dInner]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last),
          Finset.sum_eq_zero (fun l hl ↦ by
            rw [hQ_eval l (Finset.mem_erase.mp hl).1, mul_zero, zero_mul]),
          add_zero]
        exact div_nonneg (mul_nonneg (mul_nonneg (hw last).le hQ_last_pos.le)
          (hp_last_pos i).le) (hip_pos i).le
      · have hm1 : 1 ≤ m := by omega
        let s : ℝ := r (Fin.last m)
        let r' : Fin m → ℝ := fun l ↦ r l.castSucc
        let w' : Fin m → ℝ := fun l ↦ w l.castSucc * (s - r l.castSucc)
        have hr' : StrictMono r' := fun _ _ hab ↦ hr hab
        have hw' : ∀ l : Fin m, 0 < w' l := fun l ↦
          mul_pos (hw l.castSucc) (sub_pos.mpr (hr l.castSucc_lt_last))
        let ip : ℕ → ℝ := fun i ↦ dInner r w (p i) (p i)
        have hip_pos : ∀ i < m + 1, 0 < ip i := fun i hi ↦
          dInner_self_pos r hr w hw (fun h0 ↦ by have := hlc i hi; simp [h0] at this)
            (by rw [hdeg i hi]; exact hi)
        have hp_last_pos : ∀ i < m + 1, 0 < (p i).eval s := fun i hi ↦
          eval_last_pos_of_orthog (Nat.succ_le_succ (Nat.zero_le m)) r hr w hw p hdeg hlc horth
            i hi
        let p' : ℕ → Polynomial ℝ := fun k ↦
          ∑ i ∈ Finset.range (k + 1), Polynomial.C ((p i).eval s / ip i) * p i
        have hdeg_lc' : ∀ k < m, (p' k).natDegree = k ∧ 0 < (p' k).leadingCoeff := fun k hk ↦ by
          have hne : (p k).eval s / ip k ≠ 0 :=
            (div_pos (hp_last_pos k (by omega)) (hip_pos k (by omega))).ne'
          have htop_deg : (Polynomial.C ((p k).eval s / ip k) * p k).natDegree = k := by
            rw [natDegree_C_mul hne, hdeg k (by omega)]
          have htop_lc : (Polynomial.C ((p k).eval s / ip k) * p k).leadingCoeff =
              ((p k).eval s / ip k) * (p k).leadingCoeff := by
            rw [leadingCoeff_mul' (by
              rw [leadingCoeff_C]; exact mul_ne_zero hne (hlc k (by omega)).ne'), leadingCoeff_C]
          rcases eq_or_ne k 0 with rfl | hk0
          · have hp0 : p' 0 = Polynomial.C ((p 0).eval s / ip 0) * p 0 := by simp [p']
            rw [hp0, htop_deg, htop_lc]
            exact ⟨rfl, mul_pos (div_pos (hp_last_pos 0 (by omega)) (hip_pos 0 (by omega)))
              (hlc 0 (by omega))⟩
          · have hrest_le : (∑ i ∈ Finset.range k,
                Polynomial.C ((p i).eval s / ip i) * p i).natDegree ≤ k - 1 :=
              natDegree_sum_le_of_forall_le (Finset.range k)
                (fun i ↦ Polynomial.C ((p i).eval s / ip i) * p i) fun i hi ↦ by
                have hik : i < k := Finset.mem_range.mp hi
                exact le_trans (natDegree_C_mul_le _ _) (by
                  rw [hdeg i (by omega)]; exact Nat.le_pred_of_lt hik)
            have hrest_deg : (∑ i ∈ Finset.range k,
                Polynomial.C ((p i).eval s / ip i) * p i).natDegree < k :=
              lt_of_le_of_lt hrest_le (by omega)
            have heq_sum : p' k = (∑ i ∈ Finset.range k,
                Polynomial.C ((p i).eval s / ip i) * p i) +
                Polynomial.C ((p k).eval s / ip k) * p k := by
              dsimp [p']; rw [Finset.sum_range_succ]
            rw [heq_sum, natDegree_add_eq_right_of_natDegree_lt (htop_deg.symm ▸ hrest_deg),
              leadingCoeff_add_of_degree_lt (degree_lt_degree (htop_deg.symm ▸ hrest_deg)),
              htop_deg, htop_lc]
            exact ⟨rfl, mul_pos (div_pos (hp_last_pos k (by omega)) (hip_pos k (by omega)))
              (hlc k (by omega))⟩
        have horth_lt : ∀ k < m, ∀ h : Polynomial ℝ, h.natDegree < k →
            dInner r' w' (p' k) h = 0 := fun k hk h hh_deg ↦ by
          obtain ⟨A, hCD⟩ := christoffel_darboux_orthog r hr w hw p hdeg hlc horth k hk
          have hterm_eq : ∀ l : Fin m, w' l * (p' k).eval (r' l) * h.eval (r' l) =
              - (w l.castSucc * ((r l.castSucc - s) * (p' k).eval (r l.castSucc)) *
                  h.eval (r l.castSucc)) := fun l ↦ by dsimp [w', r']; ring
          have hlast0 : w (Fin.last m) * ((r (Fin.last m) - s) *
              (p' k).eval (r (Fin.last m))) * h.eval (r (Fin.last m)) = 0 := by simp [s]
          rw [dInner]; simp_rw [hterm_eq, Finset.sum_neg_distrib]
          rw [show ∑ l : Fin m, w l.castSucc * ((r l.castSucc - s) * (p' k).eval (r l.castSucc)) *
              h.eval (r l.castSucc) =
              ∑ l : Fin (m + 1), w l * ((r l - s) * (p' k).eval (r l)) * h.eval (r l) by
            rw [Fin.sum_univ_castSucc, hlast0, add_zero]]
          have hCD_eval : ∀ l : Fin (m + 1), (r l - s) * (p' k).eval (r l) =
              A * ((p k).eval s * (p (k + 1)).eval (r l) -
                (p (k + 1)).eval s * (p k).eval (r l)) := fun l ↦ by
            simpa [eval_mul, eval_sub, eval_X, eval_C] using
              congrArg (fun f : Polynomial ℝ ↦ f.eval (r l)) hCD
          simp_rw [hCD_eval]
          have hsplit_sum : ∑ l : Fin (m + 1), w l * (A * ((p k).eval s * (p (k + 1)).eval (r l) -
              (p (k + 1)).eval s * (p k).eval (r l))) * h.eval (r l) =
              A * (p k).eval s * dInner r w (p (k + 1)) h -
                A * (p (k + 1)).eval s * dInner r w (p k) h := by
            simp only [dInner, mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
            congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_ <;> ring
          rw [hsplit_sum,
            dInner_eq_zero_of_orthog_lt r w p hdeg hlc horth (by omega) (by omega),
            dInner_eq_zero_of_orthog_lt r w p hdeg hlc horth (by omega) hh_deg]; ring
        have horth' : ∀ a < m, ∀ b < m, a ≠ b → dInner r' w' (p' a) (p' b) = 0 := by
          intro a ha b hb hab; rcases lt_or_gt_of_ne hab with hlt | hgt
          · rw [dInner_symm]; exact horth_lt b hb (p' a) (by rw [(hdeg_lc' a ha).1]; exact hlt)
          · exact horth_lt a ha (p' b) (by rw [(hdeg_lc' b hb).1]; exact hgt)
        have hjm_lt : j < m := by omega
        obtain ⟨d, hd_nonneg, hd_eq⟩ := ih hm1 r' hr' w' hw' p'
          (fun k hk ↦ (hdeg_lc' k hk).1) (fun k hk ↦ (hdeg_lc' k hk).2) horth' j hjm_lt
        let c : Fin (j + 1) → ℝ := fun a ↦
          (∑ i : Fin (j + 1), if a.1 ≤ i.1 then d i else 0) * ((p a.1).eval s / ip a.1)
        refine ⟨c, fun a ↦ mul_nonneg (Finset.sum_nonneg fun i _ ↦ by
          split_ifs; exacts [hd_nonneg i, le_rfl])
          (div_nonneg (hp_last_pos a.1 (by omega)).le (hip_pos a.1 (by omega)).le), ?_⟩
        have hprod_eq : ∏ l : Fin j, (Polynomial.X - Polynomial.C (r ⟨l.1, Nat.lt_trans l.2 hj⟩)) =
            ∏ l : Fin j, (Polynomial.X - Polynomial.C (r' ⟨l.1, Nat.lt_trans l.2 hjm_lt⟩)) := rfl
        rw [hprod_eq, hd_eq]
        have hsub_sum : ∀ i : Fin (j + 1), Polynomial.C (d i) * p' i.1 =
            ∑ a : Fin (j + 1), Polynomial.C
              (if a.1 ≤ i.1 then d i * ((p a.1).eval s / ip a.1) else 0) * p a.1 := fun i ↦ by
          dsimp [p']
          rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun a ↦
            Polynomial.C (d i) * (Polynomial.C ((p a).eval s / ip a) * p a)) (i.1 + 1)]
          have hrhs : ∑ a : Fin (j + 1), Polynomial.C
              (if a.1 ≤ i.1 then d i * ((p a.1).eval s / ip a.1) else 0) * p a.1 =
              ∑ a ∈ Finset.univ.filter (fun a : Fin (j + 1) ↦ a.1 ≤ i.1),
                Polynomial.C (d i * ((p a.1).eval s / ip a.1)) * p a.1 := by
            have hite : ∀ a : Fin (j + 1),
                Polynomial.C (if a.1 ≤ i.1 then d i * ((p a.1).eval s / ip a.1) else 0) * p a.1 =
                  if a.1 ≤ i.1 then
                    Polynomial.C (d i * ((p a.1).eval s / ip a.1)) * p a.1
                  else 0 :=
              fun a ↦ by split_ifs <;> simp
            simp_rw [hite, Finset.sum_filter]
          rw [hrhs]
          refine Finset.sum_bij (fun a _ ↦ ⟨a.1, by omega⟩)
            (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ a.2⟩)
            (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
            (fun b hb ↦ ⟨⟨b.1, Nat.lt_succ_of_le (Finset.mem_filter.mp hb).2⟩,
              Finset.mem_univ _, Fin.ext rfl⟩)
            (fun a _ ↦ by dsimp; rw [← mul_assoc, ← Polynomial.C.map_mul])
        simp_rw [hsub_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.sum_mul]; congr 1
        dsimp [c]; rw [Finset.sum_mul, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

private lemma sum_Ico_cos_div (m : ℕ) (hm : 1 ≤ m) (d : ℤ) (hd : ¬ ((2 * m : ℤ) ∣ d)) :
    ∑ a ∈ Finset.Ico 1 m, Real.cos ((d : ℝ) * Real.pi / m * a) = if Even d then -1 else 0 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let θ : ℝ := (d : ℝ) * Real.pi / m
  have htrig := Real.sin_mul_sum_cos m θ 0; simp only [add_zero] at htrig
  have hsin_ne : Real.sin (θ / 2) ≠ 0 := fun h0 ↦ by
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h0; apply hd; refine ⟨k, ?_⟩
    have h1 : (k : ℝ) * Real.pi = (d : ℝ) * Real.pi / (2 * m) := by rw [hk]; dsimp [θ]; ring
    have h2 := congrArg (· * (2 * m) / Real.pi) h1
    field_simp [Real.pi_ne_zero, hm0] at h2
    exact_mod_cast (by linarith : (2 * (m : ℝ) * k) = d).symm
  have hrange_sum : ∑ a ∈ Finset.range m, Real.cos (θ * a) = if Even d then 0 else 1 := by
    have hmθ : (m : ℝ) * θ / 2 = (d : ℝ) * Real.pi / 2 := by dsimp [θ]; field_simp [hm0]
    have hm1θ : ((m : ℝ) - 1) * θ / 2 = (d : ℝ) * Real.pi / 2 - θ / 2 := by
      dsimp [θ]; field_simp [hm0]
    rw [hmθ, hm1θ] at htrig
    rcases Int.even_or_odd d with ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨s, hs⟩ h]
      have hd_eq : (d : ℝ) = 2 * s := by exact_mod_cast (by omega : d = 2 * s)
      have hsin0 : Real.sin ((d : ℝ) * Real.pi / 2) = 0 := by
        rw [hd_eq, show 2 * (s : ℝ) * Real.pi / 2 = s * Real.pi by ring]
        exact Real.sin_int_mul_pi s
      rw [hsin0, zero_mul] at htrig; exact (mul_eq_zero.mp htrig).resolve_left hsin_ne
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Int.not_even_iff_odd.mpr ⟨s, hs⟩)]
      have hd_eq : (d : ℝ) = 2 * s + 1 := by exact_mod_cast (by omega : d = 2 * s + 1)
      have hpi2 : (d : ℝ) * Real.pi / 2 = s * Real.pi + Real.pi / 2 := by rw [hd_eq]; ring
      have hsq : Real.cos (s * Real.pi) ^ 2 = 1 := by
        have h := Real.sin_sq_add_cos_sq ((s : ℝ) * Real.pi)
        rw [Real.sin_int_mul_pi, zero_pow two_ne_zero, zero_add] at h; exact h
      rw [hpi2, Real.sin_add_pi_div_two,
        show (s : ℝ) * Real.pi + Real.pi / 2 - θ / 2 =
          (s : ℝ) * Real.pi + (Real.pi / 2 - θ / 2) by ring,
        Real.cos_add, Real.sin_int_mul_pi, zero_mul, sub_zero, Real.cos_pi_div_two_sub,
        ← mul_assoc, ← sq, hsq, one_mul] at htrig
      exact mul_left_cancel₀ hsin_ne (by rw [htrig, mul_one])
  have hsplit : ∑ a ∈ Finset.range m, Real.cos (θ * a) =
      1 + ∑ a ∈ Finset.Ico 1 m, Real.cos (θ * a) := by
    have h01 : Finset.range m = insert 0 (Finset.Ico 1 m) := by
      ext a; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [h01, Finset.sum_insert (by simp), Nat.cast_zero, mul_zero, Real.cos_zero]
  rw [hsplit] at hrange_sum
  change ∑ a ∈ Finset.Ico 1 m, Real.cos (θ * a) = _
  split_ifs at hrange_sum ⊢ <;> linarith

private lemma discrete_orthog_U {m : ℕ} (hm : 2 ≤ m) :
    let r : Fin (m - 1) → ℝ := fun l ↦ chebyshevNode m (l.1 + 1)
    let w : Fin (m - 1) → ℝ := fun l ↦ (Real.sin (Real.pi * ((m : ℝ) - (l.1 + 1 : ℕ)) / m)) ^ 2
    ∀ j < m - 1, ∀ k < m - 1, j ≠ k →
      dInner r w (Polynomial.Chebyshev.U ℝ j) (Polynomial.Chebyshev.U ℝ k) = 0 := by
  intro r w j hj k hk hjk
  have hterm : ∀ l : Fin (m - 1),
      w l * (Polynomial.Chebyshev.U ℝ j).eval (r l) * (Polynomial.Chebyshev.U ℝ k).eval (r l) =
        Real.sin ((j + 1 : ℕ) * (Real.pi * ((m : ℝ) - (l.1 + 1 : ℕ)) / m)) *
          Real.sin ((k + 1 : ℕ) * (Real.pi * ((m : ℝ) - (l.1 + 1 : ℕ)) / m)) := fun l ↦ by
    have hUj := Polynomial.Chebyshev.U_real_cos (Real.pi * ((m : ℝ) - (l.1 + 1 : ℕ)) / m) j
    have hUk := Polynomial.Chebyshev.U_real_cos (Real.pi * ((m : ℝ) - (l.1 + 1 : ℕ)) / m) k
    dsimp [w, r, chebyshevNode] at *; push_cast at hUj hUk ⊢
    calc (Real.sin _) ^ 2 * (Polynomial.Chebyshev.U ℝ j).eval (Real.cos _) *
          (Polynomial.Chebyshev.U ℝ k).eval (Real.cos _)
      _ = ((Polynomial.Chebyshev.U ℝ j).eval (Real.cos _) * Real.sin _) *
          ((Polynomial.Chebyshev.U ℝ k).eval (Real.cos _) * Real.sin _) := by ring
      _ = _ := by rw [hUj, hUk]
  dsimp [dInner]; simp_rw [hterm]
  have hsum_Ico : ∑ l : Fin (m - 1),
      Real.sin ((j + 1 : ℕ) * (Real.pi * ((m : ℝ) - (l.1 + 1 : ℕ)) / m)) *
        Real.sin ((k + 1 : ℕ) * (Real.pi * ((m : ℝ) - (l.1 + 1 : ℕ)) / m)) =
      ∑ a ∈ Finset.Ico 1 m,
        Real.sin ((j + 1 : ℕ) * (Real.pi * a / m)) * Real.sin ((k + 1 : ℕ) * (Real.pi * a / m)) :=
    Finset.sum_bij (fun l _ ↦ m - (l.1 + 1))
      (fun l _ ↦ Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by omega))
      (fun a ha ↦ ⟨⟨m - 1 - a, by have := Finset.mem_Ico.mp ha; omega⟩,
        Finset.mem_univ _, by dsimp; have := Finset.mem_Ico.mp ha; omega⟩)
      (fun l _ ↦ by rw [Nat.cast_sub (by omega)])
  rw [hsum_Ico]
  have hprod_cos : ∀ a : ℕ, Real.sin ((j + 1 : ℕ) * (Real.pi * a / m)) *
      Real.sin ((k + 1 : ℕ) * (Real.pi * a / m)) =
      (1 / 2 : ℝ) * (Real.cos ((((j : ℤ) - k : ℤ) : ℝ) * Real.pi / m * a) -
        Real.cos ((((j : ℤ) + k + 2 : ℤ) : ℝ) * Real.pi / m * a)) := fun a ↦ by
    have hsub : Real.cos ((((j : ℤ) - k : ℤ) : ℝ) * Real.pi / m * a) =
        Real.cos ((j + 1 : ℕ) * (Real.pi * a / m) - (k + 1 : ℕ) * (Real.pi * a / m)) := by
      congr 1; push_cast; ring
    have hadd : Real.cos ((((j : ℤ) + k + 2 : ℤ) : ℝ) * Real.pi / m * a) =
        Real.cos ((j + 1 : ℕ) * (Real.pi * a / m) + (k + 1 : ℕ) * (Real.pi * a / m)) := by
      congr 1; push_cast; ring
    rw [hsub, hadd, Real.cos_sub, Real.cos_add]; ring
  simp_rw [hprod_cos, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hd1 : ¬ ((2 * m : ℤ) ∣ (j : ℤ) - k) := fun ⟨q, hq⟩ ↦ by
    have hlt1 : (j : ℤ) - k < 2 * m := by omega
    have hlt2 : -(2 * (m : ℤ)) < (j : ℤ) - k := by omega
    have hm_z : (1 : ℤ) ≤ m := by omega
    have hq0 : q = 0 := by nlinarith
    rw [hq0, mul_zero] at hq; exact hjk (by omega)
  have hd2 : ¬ ((2 * m : ℤ) ∣ (j : ℤ) + k + 2) := fun ⟨q, hq⟩ ↦ by
    have hlt1 : (j : ℤ) + k + 2 < 2 * m := by omega
    have hpos : (0 : ℤ) < (j : ℤ) + k + 2 := by omega
    have hm_z : (1 : ℤ) ≤ m := by omega
    have hq1 : 1 ≤ q := by nlinarith
    nlinarith
  rw [sum_Ico_cos_div m (by omega) ((j : ℤ) - k) hd1,
    sum_Ico_cos_div m (by omega) ((j : ℤ) + k + 2) hd2]
  have hev : Even ((j : ℤ) - k) ↔ Even ((j : ℤ) + k + 2) := by
    simp only [Int.even_sub, Int.even_add]
    have h2 : Even (2 : ℤ) := ⟨1, rfl⟩
    tauto
  by_cases h : Even ((j : ℤ) + k + 2) <;> simp [hev.mpr, mt hev.mp, h]

/-- **Christoffel--Darboux positivity for interior Chebyshev-U partial products:** for `m ≥ 1`
and `j < m`, `∏_{l=1}^j (X - C (t_{l, m}))` is a nonnegative linear combination of
`U ℝ 0, ..., U ℝ j`. -/
theorem prod_chebyshevNode_interior_mem_nonneg_span_U {m j : ℕ} (hm : 1 ≤ m) (hj : j < m) :
    ∃ c : Fin (j + 1) → ℝ, (∀ i, 0 ≤ c i) ∧
      ∏ l : Fin j, (Polynomial.X - Polynomial.C (chebyshevNode m (l.1 + 1))) =
        ∑ i : Fin (j + 1), Polynomial.C (c i) * Polynomial.Chebyshev.U ℝ i.1 := by
  by_cases hjm : j = m - 1
  · subst hjm
    refine ⟨fun i ↦ if i.1 = m - 1 then ((2 : ℝ) ^ (m - 1))⁻¹ else 0,
      fun i ↦ by dsimp; split_ifs; exacts [inv_nonneg.mpr (by positivity), le_rfl], ?_⟩
    rw [Finset.sum_eq_single (Fin.last (m - 1))]
    · simp only [Fin.val_last, ↓reduceIte]; exact prod_X_sub_chebyshevNode_eq_U hm
    · intro i _ hi; simp [show i.1 ≠ m - 1 from fun h ↦ hi (Fin.ext h)]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · have hm2 : 2 ≤ m := by omega
    let r : Fin (m - 1) → ℝ := fun l ↦ chebyshevNode m (l.1 + 1)
    let w : Fin (m - 1) → ℝ := fun l ↦ (Real.sin (Real.pi * ((m : ℝ) - (l.1 + 1 : ℕ)) / m)) ^ 2
    have hw : ∀ l : Fin (m - 1), 0 < w l := fun l ↦ by
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hpos : 0 < Real.pi * ((m : ℝ) - (l.1 + 1 : ℕ)) / m := by
        have : (0 : ℝ) < (m : ℝ) - (l.1 + 1 : ℕ) := by
          have : l.1 + 1 < m := by omega
          exact_mod_cast sub_pos.mpr (Nat.cast_lt (α := ℝ).mpr this)
        positivity
      have hlt : Real.pi * ((m : ℝ) - (l.1 + 1 : ℕ)) / m < Real.pi := by
        rw [div_lt_iff₀ hm_pos]
        have : (0 : ℝ) < (l.1 + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
        nlinarith [Real.pi_pos]
      exact sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hpos hlt)
    exact prod_X_sub_C_mem_nonneg_span_of_discrete_orthog (m - 1) (by omega) r
      (fun a b hab ↦ chebyshevNode_strictMono hm
        (show a.1 + 1 ≤ m by omega) (show b.1 + 1 ≤ m by omega) (Nat.add_lt_add_right hab 1))
      w hw (fun k ↦ Polynomial.Chebyshev.U ℝ k)
      (fun k _ ↦ Polynomial.Chebyshev.natDegree_U_natCast ℝ k)
      (fun k _ ↦ by rw [Polynomial.Chebyshev.leadingCoeff_U_natCast]; positivity)
      (discrete_orthog_U hm2) j (by omega)

/-- **Chebyshev-PSD property for partial products at `t_{0, m}, ..., t_{j, m}`** (`j < m`,
`m ≥ 1`). -/
theorem isChebyshevPSD_prod_chebyshevNode {m j : ℕ} (hm : 1 ≤ m) (hj : j < m) :
    IsChebyshevPSD (∏ l : Fin (j + 1), (Polynomial.X - Polynomial.C (chebyshevNode m l.1))) := by
  rw [Fin.prod_univ_succ, Fin.val_zero, chebyshevNode_zero hm, map_neg, map_one, sub_neg_eq_add]
  refine isChebyshevPSD_mul isChebyshevPSD_X_add_one ?_
  obtain ⟨c, hc, heq⟩ := prod_chebyshevNode_interior_mem_nonneg_span_U hm hj
  have hprod : ∏ i : Fin j, (Polynomial.X - Polynomial.C (chebyshevNode m i.succ.1)) =
      ∏ i : Fin j, (Polynomial.X - Polynomial.C (chebyshevNode m (i.1 + 1))) := rfl
  rw [hprod, heq]
  exact isChebyshevPSD_sum Finset.univ fun i _ ↦ by
    rw [← Polynomial.algebraMap_eq, ← Algebra.smul_def]
    exact isChebyshevPSD_smul (hc i) (isChebyshevPSD_U i.1)

/-- The doubled Chebyshev node sequence `T = (t_{0,m}, t_{0,m}, ..., t_{m-1,m}, t_{m-1,m})`
for `m ≥ 1`, indexed by `Fin ((2 * m - 1) + 1)`. -/
noncomputable def chebyshevDoubledNodes (m : ℕ) : Fin ((2 * m - 1) + 1) → ℝ :=
  fun i ↦ chebyshevNode m (i.1 / 2)

/-- Unapplied definitional unfolding for `chebyshevDoubledNodes`. -/
theorem chebyshevDoubledNodes_def (m : ℕ) :
    chebyshevDoubledNodes m = fun i ↦ chebyshevNode m (i.1 / 2) := rfl

private lemma prod_range_doubled {α : Type*} [CommMonoid α] (g : ℕ → α) (n : ℕ) :
    ∏ i ∈ Finset.range (2 * n), g (i / 2) = ∏ j ∈ Finset.range n, (g j * g j) := by
  induction n with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, ih,
      mul_assoc, show (2 * r + 1) / 2 = r by omega, show (2 * r) / 2 = r by omega]

private lemma prod_chebyshevDoubledNodes_even (m r : ℕ) (hm : 1 ≤ m) (hr : 2 * r ≤ 2 * m) :
    ∏ i : Fin (2 * r),
      (Polynomial.X - Polynomial.C (chebyshevDoubledNodes m ⟨i.1, by omega⟩)) =
      (∏ j : Fin r, (Polynomial.X - Polynomial.C (chebyshevNode m j.1))) ^ 2 := by
  have hlhs : ∏ i : Fin (2 * r),
      (Polynomial.X - Polynomial.C (chebyshevDoubledNodes m ⟨i.1, by omega⟩)) =
      ∏ i ∈ Finset.range (2 * r), (Polynomial.X - Polynomial.C (chebyshevNode m (i / 2))) := by
    rw [← Fin.prod_univ_eq_prod_range]; rfl
  rw [hlhs, sq, ← Finset.prod_mul_distrib,
    Fin.prod_univ_eq_prod_range (fun j ↦
      (Polynomial.X - Polynomial.C (chebyshevNode m j)) *
        (Polynomial.X - Polynomial.C (chebyshevNode m j)))]
  exact prod_range_doubled (fun j ↦ Polynomial.X - Polynomial.C (chebyshevNode m j)) r

/-- Every partial product `partialProd (chebyshevDoubledNodes m) k` (`k ≤ 2 * m`, `m ≥ 1`) is
Chebyshev-PSD. -/
theorem isChebyshevPSD_partialProd_chebyshevDoubledNodes {m : ℕ} (hm : 1 ≤ m) {k : ℕ}
    (hk : k ≤ 2 * m) :
    IsChebyshevPSD (partialProd (chebyshevDoubledNodes m) k (by omega)) := by
  rw [partialProd_def]
  rcases Nat.even_or_odd' k with ⟨r, rfl | rfl⟩
  · rw [prod_chebyshevDoubledNodes_even m r hm hk]
    rcases eq_or_ne r 0 with rfl | hr0
    · simpa using isChebyshevPSD_one
    · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
      exact isChebyshevPSD_pow (isChebyshevPSD_prod_chebyshevNode hm (by omega)) 2
  · rw [Fin.prod_univ_castSucc]
    have hleft : ∏ i : Fin (2 * r),
        (Polynomial.X - Polynomial.C (chebyshevDoubledNodes m ⟨(Fin.castSucc i).1, by omega⟩)) =
        (∏ j : Fin r, (Polynomial.X - Polynomial.C (chebyshevNode m j.1))) ^ 2 := by
      simpa using prod_chebyshevDoubledNodes_even m r hm (by omega)
    have hright : Polynomial.X -
        Polynomial.C (chebyshevDoubledNodes m ⟨(Fin.last (2 * r)).1, by omega⟩) =
        Polynomial.X - Polynomial.C (chebyshevNode m r) := by
      simp [chebyshevDoubledNodes, show (2 * r) / 2 = r by omega]
    rw [hleft, hright]
    rcases eq_or_ne r 0 with rfl | hr0
    · simpa [chebyshevNode_zero hm, one_mul, sub_neg_eq_add] using isChebyshevPSD_X_add_one
    · have hprod_split :
          (∏ j : Fin r, (Polynomial.X - Polynomial.C (chebyshevNode m j.1))) ^ 2 *
            (Polynomial.X - Polynomial.C (chebyshevNode m r)) =
          (∏ j : Fin r, (Polynomial.X - Polynomial.C (chebyshevNode m j.1))) *
            (∏ j : Fin (r + 1), (Polynomial.X - Polynomial.C (chebyshevNode m j.1))) := by
        rw [Fin.prod_univ_castSucc, sq, Fin.val_last]
        have hc : ∏ i : Fin r, (Polynomial.X - Polynomial.C (chebyshevNode m (Fin.castSucc i).1)) =
            ∏ i : Fin r, (Polynomial.X - Polynomial.C (chebyshevNode m i.1)) := rfl
        rw [hc, mul_assoc]
      rw [hprod_split]
      obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
      exact isChebyshevPSD_mul (isChebyshevPSD_prod_chebyshevNode hm (by omega))
        (isChebyshevPSD_prod_chebyshevNode hm (by omega))

/-- For `f ∈ C^∞` with `0 ≤ iteratedDeriv n f t` on `[-1, 1]`, the doubled-node Hermite
interpolant `hermiteInterp f (chebyshevDoubledNodes m)` is Chebyshev-PSD. -/
theorem isChebyshevPSD_hermiteInterp_chebyshevDoubledNodes {m : ℕ} (hm : 1 ≤ m)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    (hf_am : ∀ n : ℕ, ∀ t ∈ Set.Icc (-1) 1, 0 ≤ iteratedDeriv n f t) :
    IsChebyshevPSD (hermiteInterp f (chebyshevDoubledNodes m)) := by
  rw [hermiteInterp_def]
  refine isChebyshevPSD_sum Finset.univ fun k _ ↦ ?_
  have hnodes : ∀ i : Fin (k.1 + 1),
      chebyshevDoubledNodes m ⟨i.1, by omega⟩ ∈ Set.Icc (-1) 1 := fun _ ↦
    chebyshevNode_mem_Icc _ _
  obtain ⟨ξ, hξ, hξ_eq⟩ :=
    exists_iteratedDeriv_eq_factorial_mul_hermiteDivDiff (hf.of_le le_top) hnodes
  have hdd_nonneg : 0 ≤ hermiteDivDiff f (fun i : Fin (k.1 + 1) ↦
      chebyshevDoubledNodes m ⟨i.1, by omega⟩) := by
    rw [← hξ_eq]; exact div_nonneg (hf_am k.1 ξ hξ) (Nat.cast_nonneg _)
  rw [← Polynomial.algebraMap_eq, ← Algebra.smul_def]
  exact isChebyshevPSD_smul hdd_nonneg
    (isChebyshevPSD_partialProd_chebyshevDoubledNodes hm (by omega))

/-- The doubled-node Hermite interpolant has `natDegree ≤ 2 * m - 1`. -/
theorem natDegree_hermiteInterp_chebyshevDoubledNodes_le (m : ℕ) (f : ℝ → ℝ) :
    (hermiteInterp f (chebyshevDoubledNodes m)).natDegree ≤ 2 * m - 1 :=
  natDegree_hermiteInterp_le f (chebyshevDoubledNodes m)

/-- For `f ∈ C^∞` with `0 ≤ iteratedDeriv n f t` on `[-1, 1]`, the doubled-node Hermite
interpolant satisfies `(hermiteInterp f (chebyshevDoubledNodes m)).eval t ≤ f t` on `[-1, 1]`. -/
theorem eval_hermiteInterp_chebyshevDoubledNodes_le {m : ℕ} (hm : 1 ≤ m)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    (hf_am : ∀ n : ℕ, ∀ t ∈ Set.Icc (-1) 1, 0 ≤ iteratedDeriv n f t)
    {t : ℝ} (ht : t ∈ Set.Icc (-1) 1) :
    (hermiteInterp f (chebyshevDoubledNodes m)).eval t ≤ f t := by
  have hnodes : ∀ i : Fin ((2 * m - 1) + 1), chebyshevDoubledNodes m i ∈ Set.Icc (-1) 1 := fun _ ↦
    chebyshevNode_mem_Icc _ _
  have hprod_nonneg : 0 ≤ ∏ i : Fin ((2 * m - 1) + 1), (t - chebyshevDoubledNodes m i) := by
    let e : Fin ((2 * m - 1) + 1) ≃ Fin (2 * m) := finCongr (by omega)
    rw [← Equiv.prod_comp e.symm]
    have hsq : ∏ i : Fin (2 * m), (t - chebyshevDoubledNodes m (e.symm i)) =
        (∏ j : Fin m, (t - chebyshevNode m j.1)) ^ 2 := by
      have hlhs : ∏ i : Fin (2 * m), (t - chebyshevDoubledNodes m (e.symm i)) =
          ∏ i ∈ Finset.range (2 * m), (t - chebyshevNode m (i / 2)) := by
        rw [← Fin.prod_univ_eq_prod_range]
        exact Finset.prod_congr rfl fun i _ ↦ by simp [chebyshevDoubledNodes, e]
      rw [hlhs, sq, ← Finset.prod_mul_distrib,
        Fin.prod_univ_eq_prod_range (fun j ↦ (t - chebyshevNode m j) * (t - chebyshevNode m j))]
      exact prod_range_doubled (fun j ↦ t - chebyshevNode m j) m
    rw [hsq]; exact sq_nonneg _
  have hsub := hermiteInterp_sub_nonneg_of_deriv_nonneg (hf.of_le le_top) hnodes
    (fun ξ hξ ↦ hf_am ((2 * m - 1) + 1) ξ hξ) ht hprod_nonneg
  linarith

/-- The doubled-node Hermite interpolant equals `f` at every node `chebyshevNode m j` (`j < m`). -/
theorem eval_hermiteInterp_chebyshevDoubledNodes_eq {m : ℕ} (hm : 1 ≤ m)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) {j : ℕ} (hj : j < m) :
    (hermiteInterp f (chebyshevDoubledNodes m)).eval (chebyshevNode m j) =
      f (chebyshevNode m j) := by
  have h2j : 2 * j < (2 * m - 1) + 1 := by omega
  have hnode : chebyshevDoubledNodes m ⟨2 * j, h2j⟩ = chebyshevNode m j := by
    simp [chebyshevDoubledNodes]
  rw [← hnode]
  exact eval_hermiteInterp_at_node (hf.of_le le_top) (chebyshevDoubledNodes m) ⟨2 * j, h2j⟩

/-- The derivative of the doubled-node Hermite interpolant equals `deriv f` at every node
`chebyshevNode m j` (`j < m`). -/
theorem deriv_eval_hermiteInterp_chebyshevDoubledNodes_eq {m : ℕ} (hm : 1 ≤ m)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) {j : ℕ} (hj : j < m) :
    deriv (fun t ↦ (hermiteInterp f (chebyshevDoubledNodes m)).eval t) (chebyshevNode m j) =
      deriv f (chebyshevNode m j) := by
  have hsub : ({⟨2 * j, by omega⟩, ⟨2 * j + 1, by omega⟩} : Finset (Fin ((2 * m - 1) + 1))) ⊆
      Finset.univ.filter fun i ↦ chebyshevDoubledNodes m i = chebyshevNode m j := by
    intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
    rcases hi with rfl | rfl <;>
      simp [chebyshevDoubledNodes, show (2 * j + 1) / 2 = j by omega]
  have hcard : 2 ≤ #(Finset.univ.filter fun i : Fin ((2 * m - 1) + 1) ↦
      chebyshevDoubledNodes m i = chebyshevNode m j) := by
    have hne : (⟨2 * j, by omega⟩ : Fin ((2 * m - 1) + 1)) ≠ ⟨2 * j + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    calc 2 = #({⟨2 * j, by omega⟩, ⟨2 * j + 1, by omega⟩} : Finset (Fin ((2 * m - 1) + 1))) := by
          rw [Finset.card_pair hne]
      _ ≤ _ := Finset.card_le_card hsub
  simpa [iteratedDeriv_one] using
    iteratedDeriv_eval_hermiteInterp_eq (hf.of_le le_top) (chebyshevDoubledNodes m)
      (chebyshevNode m j) 1 (by omega)

end ChristoffelDarbouxPositivity

end Papers.arxiv_2307_15822
