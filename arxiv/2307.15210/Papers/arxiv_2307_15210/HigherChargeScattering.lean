module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Fring, Bethan Turner, "Integrable
   scattering theory with higher derivative Hamiltonians", arXiv:2307.15210 (v1),
   https://arxiv.org/abs/2307.15210v1, DOI: https://doi.org/10.1140/epjp/s13360-023-04726-3.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LaxPair
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Papers.arxiv_2307_15210.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Topology.Order.IntermediateValue

/-!
# Integrable Scattering Theory with Higher-Charge Hamiltonians

Formalization of Section 3 (`Calogero.tex:160–247`) of `arXiv:2307.15210v1`:

1. **Spatial ordering preservation** (`Calogero.tex:163–166`): topological non-crossing and
   uniform positive separation bounds `√(g / E)` (rational Calogero) and `arsinh √(g / E)`
   (hyperbolic Calogero–Moser) from $Q_2$ energy bounds.
2. **Lax pair isospectrality & asymptotic momentum equality** (`Calogero.tex:169–173`): power-trace
   conservation, Newton's identities (`MvPolynomial.mul_esymm_eq_sum`), and Vieta's formula
   (`Multiset.prod_X_sub_X_eq_sum_esymm`) showing equality of asymptotic momentum multisets.
3. **Asymptotic velocity ordering** (`Calogero.tex:169–172`): monotonicity of asymptotic
   velocities `(p_i^±)^{m - 1}` (repaired exponent `m - 1` vs. printed `m` in
   `Calogero.tex:171`) along ordered trajectories.
4. **Two-particle polynomial reduction & quadratures** (`Calogero.tex:186–246`): Waring/Newton
   polynomial representation of `twoBodyQ`, algebraic momentum inversion, velocity-difference
   derivative formula (`(p₁⁻)^{n-1} - (p₂⁻)^{n-1}`), exact Calogero and Calogero–Moser
   quadratures via `HasDerivAt`, turning-point matching, and asymptotic phase shifts.
5. **Two-particle and multi-particle phase-shift formulas** (`Calogero.tex:178–185`):
   `twoParticleShiftC`, `twoParticleShiftCM`, `overallPhaseShift`, symmetry, off-diagonal
   nonnegativity/positivity, diagonal singularity (`tendsto_twoParticleShiftCM_atTop`), diagonal
   exclusion (`overallPhaseShift_eq_sum_erase`), and zero total shift.
-/

public section

namespace Papers.arxiv_2307_15210

open scoped ComplexConjugate InnerProductSpace Matrix Real Topology
open Filter

/-! ### 1. Spatial Ordering Preservation (`Calogero.tex:163–166`) -/

/-- A continuous curve of particle positions with pairwise distinct coordinates on a preconnected
real domain preserves strict pairwise ordering. -/
theorem spatial_ordering_of_continuous_ne {n : ℕ} {s : Set ℝ} (hs : IsPreconnected s)
    {q : ℝ → EuclideanSpace ℝ (Fin (n + 1))} {i j : Fin (n + 1)}
    (hq : ContinuousOn (fun t ↦ q t i - q t j) s)
    (hne : ∀ t ∈ s, q t i ≠ q t j) {t₀ : ℝ} (ht₀ : t₀ ∈ s) (hord : q t₀ j < q t₀ i) :
    ∀ t ∈ s, q t j < q t i := by
  intro t ht
  by_contra hnot
  have hlt : q t i < q t j := lt_of_le_of_ne (not_lt.mp hnot) (hne t ht)
  have hmem0 : (0 : ℝ) ∈ Set.Icc (q t i - q t j) (q t₀ i - q t₀ j) :=
    ⟨sub_nonpos.mpr hlt.le, sub_nonneg.mpr hord.le⟩
  obtain ⟨r, hrs, hr0⟩ := (hs.image _ hq).ordConnected.out ⟨t, ht, rfl⟩ ⟨t₀, ht₀, rfl⟩ hmem0
  exact hne r hrs (sub_eq_zero.mp hr0)

private theorem abs_sub_ge_of_continuous_nonzero_bound {s : Set ℝ} (hs : IsPreconnected s)
    {f : ℝ → ℝ} (hf : ContinuousOn f s) {δ t₀ : ℝ} (hδ : 0 < δ) (ht₀ : t₀ ∈ s)
    (hf₀ : 0 < f t₀) (hbound : ∀ t ∈ s, f t ≠ 0 → δ ≤ |f t|) :
    ∀ t ∈ s, δ ≤ f t := by
  have hδ₀ : δ ≤ f t₀ := by simpa [abs_of_pos hf₀] using hbound t₀ ht₀ hf₀.ne'
  intro t ht
  by_contra hlt
  rw [not_le] at hlt
  rcases lt_or_ge 0 (f t) with hpos | hnonpos
  · have hb := hbound t ht hpos.ne'
    rw [abs_of_pos hpos] at hb
    linarith
  · have hmem : δ / 2 ∈ Set.Icc (f t) (f t₀) := ⟨by linarith, by linarith⟩
    obtain ⟨r, hrs, hr⟩ := (hs.image _ hf).ordConnected.out ⟨t, ht, rfl⟩ ⟨t₀, ht₀, rfl⟩ hmem
    have hb := hbound r hrs (by linarith)
    rw [hr, abs_of_pos (by linarith)] at hb
    linarith

/-- Every nonnegative CMS potential summand is bounded above by the total Hamiltonian. -/
theorem potential_term_le_cmsHamiltonian {ℓ : ℕ} {ι : Type*} [Fintype ι]
    (α : ι → EuclideanSpace ℝ (Fin ℓ)) {c : ι → ℝ} (hc : ∀ b, 0 ≤ c b)
    {V : ℝ → ℝ} (hV : ∀ x, 0 ≤ V x) (x : PhaseSpace ℓ) (a : ι) :
    c a * V ⟪α a, x.1⟫_ℝ ≤ cmsHamiltonian α c V x := by
  rw [cmsHamiltonian_def]
  have hkin : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin ℓ, (x.2 i) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have hpot : c a * V ⟪α a, x.1⟫_ℝ ≤ ∑ b : ι, c b * V ⟪α b, x.1⟫_ℝ :=
    Finset.single_le_sum (f := fun b : ι ↦ c b * V ⟪α b, x.1⟫_ℝ)
      (fun b _ ↦ mul_nonneg (hc b) (hV _)) (Finset.mem_univ a)
  linarith

/-- Under an energy upper bound `cmsHamiltonian α c calogeroV ≤ E`, any pair `(i, j)` appearing as
a positive root `typeAPosRoot i j` with positive coupling `c a > 0` maintains strict spatial
ordering and uniform separation `q t i - q t j ≥ √(c a / E)` along any continuous trajectory. -/
theorem calogero_ordering_and_gap_of_energy_le {n : ℕ} {ι : Type*} [Fintype ι]
    (α : ι → EuclideanSpace ℝ (Fin (n + 1))) {c : ι → ℝ} (hc : ∀ b, 0 ≤ c b)
    (a : ι) {i j : Fin (n + 1)} (ha : α a = typeAPosRoot i j) (hca : 0 < c a) (E : ℝ)
    {q p : ℝ → EuclideanSpace ℝ (Fin (n + 1))}
    (hq : Continuous (fun t ↦ q t i - q t j))
    (hE : ∀ t, cmsHamiltonian α c calogeroV (q t, p t) ≤ E)
    {t₀ : ℝ} (hinit : q t₀ j < q t₀ i) :
    ∀ t, Real.sqrt (c a / E) ≤ q t i - q t j ∧ q t j < q t i := by
  have hVnonneg : ∀ x : ℝ, 0 ≤ calogeroV x := fun x ↦ by simp only [calogeroV_apply]; positivity
  have h0_pos : 0 < q t₀ i - q t₀ j := sub_pos.mpr hinit
  have hle0 : c a * calogeroV (q t₀ i - q t₀ j) ≤ E := by
    have hp := potential_term_le_cmsHamiltonian α hc hVnonneg (q t₀, p t₀) a
    rw [ha, inner_typeAPosRoot] at hp
    exact hp.trans (hE t₀)
  have hEpos : 0 < E :=
    (mul_pos hca (by simp only [calogeroV_apply]; positivity)).trans_le hle0
  have hδpos : 0 < Real.sqrt (c a / E) := Real.sqrt_pos.mpr (div_pos hca hEpos)
  have hbound : ∀ t ∈ (Set.univ : Set ℝ), q t i - q t j ≠ 0 →
      Real.sqrt (c a / E) ≤ |q t i - q t j| := by
    intro t _ hne
    have hp := potential_term_le_cmsHamiltonian α hc hVnonneg (q t, p t) a
    rw [ha, inner_typeAPosRoot, calogeroV_apply] at hp
    have hle : c a / (q t i - q t j) ^ 2 ≤ E := by
      calc c a / (q t i - q t j) ^ 2 = c a * (1 / (q t i - q t j) ^ 2) := by ring
        _ ≤ E := hp.trans (hE t)
    have hdiv : c a / E ≤ (q t i - q t j) ^ 2 := (div_le_iff₀ hEpos).mpr <| by
      have hmul : (c a / (q t i - q t j) ^ 2) * (q t i - q t j) ^ 2 = c a := by field_simp [hne]
      nlinarith [sq_nonneg (q t i - q t j)]
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hdiv
  have hgap := abs_sub_ge_of_continuous_nonzero_bound isPreconnected_univ
    hq.continuousOn hδpos (Set.mem_univ t₀) h0_pos hbound
  intro t
  exact ⟨hgap t (Set.mem_univ t), sub_pos.mp (hδpos.trans_le (hgap t (Set.mem_univ t)))⟩

/-- Rational Calogero spatial ordering preservation (`Calogero.tex:163–166`) for the $A_n$
positive-root Hamiltonian with uniform coupling `g > 0`. -/
theorem calogero_spatial_ordering_of_energy_le {n : ℕ} {g E : ℝ} (hg : 0 < g)
    {q p : ℝ → EuclideanSpace ℝ (Fin (n + 1))} (hq : Continuous q)
    (hE : ∀ t, cmsHamiltonian
      (fun e : {e : Fin (n + 1) × Fin (n + 1) // e.1 < e.2} ↦ typeAPosRoot e.1.1 e.1.2)
      (fun _ ↦ g) calogeroV (q t, p t) ≤ E)
    {t₀ : ℝ} (hinit : ∀ i j : Fin (n + 1), i < j → q t₀ j < q t₀ i) :
    ∀ t (i j : Fin (n + 1)), i < j → Real.sqrt (g / E) ≤ q t i - q t j ∧ q t j < q t i := by
  intro t i j hij
  have hcont : Continuous (fun s ↦ q s i - q s j) :=
    ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp hq).sub
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).comp hq)
  exact calogero_ordering_and_gap_of_energy_le
    (fun e : {e : Fin (n + 1) × Fin (n + 1) // e.1 < e.2} ↦ typeAPosRoot e.1.1 e.1.2)
    (fun _ ↦ hg.le) ⟨(i, j), hij⟩ rfl hg E hcont hE (hinit i j hij) t

/-- Hyperbolic Calogero–Moser spatial ordering and uniform gap `q t i - q t j ≥ arsinh √(c a / E)`
under an energy bound `cmsHamiltonian α c calogeroMoserV ≤ E`. -/
theorem calogeroMoser_ordering_and_gap_of_energy_le {n : ℕ} {ι : Type*} [Fintype ι]
    (α : ι → EuclideanSpace ℝ (Fin (n + 1))) {c : ι → ℝ} (hc : ∀ b, 0 ≤ c b)
    (a : ι) {i j : Fin (n + 1)} (ha : α a = typeAPosRoot i j) (hca : 0 < c a) (E : ℝ)
    {q p : ℝ → EuclideanSpace ℝ (Fin (n + 1))}
    (hq : Continuous (fun t ↦ q t i - q t j))
    (hE : ∀ t, cmsHamiltonian α c calogeroMoserV (q t, p t) ≤ E)
    {t₀ : ℝ} (hinit : q t₀ j < q t₀ i) :
    ∀ t, Real.arsinh (Real.sqrt (c a / E)) ≤ q t i - q t j ∧
      Real.sqrt (c a / E) ≤ Real.sinh (q t i - q t j) ∧ q t j < q t i := by
  have hVnonneg : ∀ x : ℝ, 0 ≤ calogeroMoserV x := fun x ↦ by
    simp only [calogeroMoserV_apply]; positivity
  have h0_pos : 0 < q t₀ i - q t₀ j := sub_pos.mpr hinit
  have hle0 : c a * calogeroMoserV (q t₀ i - q t₀ j) ≤ E := by
    have hp := potential_term_le_cmsHamiltonian α hc hVnonneg (q t₀, p t₀) a
    rw [ha, inner_typeAPosRoot] at hp
    exact hp.trans (hE t₀)
  have hEpos : 0 < E := by
    have hpot : 0 < c a * calogeroMoserV (q t₀ i - q t₀ j) := by
      simp only [calogeroMoserV_apply]
      exact mul_pos hca (div_pos one_pos (sq_pos_of_pos (Real.sinh_pos_iff.mpr h0_pos)))
    exact hpot.trans_le hle0
  have hδpos : 0 < Real.arsinh (Real.sqrt (c a / E)) :=
    Real.arsinh_pos_iff.mpr (Real.sqrt_pos.mpr (div_pos hca hEpos))
  have hbound : ∀ t ∈ (Set.univ : Set ℝ), q t i - q t j ≠ 0 →
      Real.arsinh (Real.sqrt (c a / E)) ≤ |q t i - q t j| := by
    intro t _ hne
    have hp := potential_term_le_cmsHamiltonian α hc hVnonneg (q t, p t) a
    rw [ha, inner_typeAPosRoot, calogeroMoserV_apply] at hp
    have hsne : Real.sinh (q t i - q t j) ≠ 0 := Real.sinh_ne_zero.mpr hne
    have hdiv : c a / E ≤ Real.sinh (q t i - q t j) ^ 2 := (div_le_iff₀ hEpos).mpr <| by
      have hle : c a / Real.sinh (q t i - q t j) ^ 2 ≤ E := by
        calc c a / Real.sinh (q t i - q t j) ^ 2 =
            c a * (1 / Real.sinh (q t i - q t j) ^ 2) := by ring
          _ ≤ E := hp.trans (hE t)
      have hmul : (c a / Real.sinh (q t i - q t j) ^ 2) * Real.sinh (q t i - q t j) ^ 2 = c a := by
        field_simp [hsne]
      nlinarith [sq_nonneg (Real.sinh (q t i - q t j))]
    have hsinh_abs : Real.sqrt (c a / E) ≤ Real.sinh |q t i - q t j| := by
      have habs : |Real.sinh (q t i - q t j)| = Real.sinh |q t i - q t j| := by
        rcases le_or_gt 0 (q t i - q t j) with h | h
        · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.mpr h)]
        · rw [abs_of_neg h, Real.sinh_neg, abs_of_neg (Real.sinh_neg_iff.mpr h)]
      rw [← habs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hdiv
    simpa [Real.arsinh_sinh] using Real.arsinh_le_arsinh.mpr hsinh_abs
  have hgap := abs_sub_ge_of_continuous_nonzero_bound isPreconnected_univ
    hq.continuousOn hδpos (Set.mem_univ t₀) h0_pos hbound
  intro t
  have ht := hgap t (Set.mem_univ t)
  have hsinh : Real.sqrt (c a / E) ≤ Real.sinh (q t i - q t j) := by
    calc Real.sqrt (c a / E) = Real.sinh (Real.arsinh (Real.sqrt (c a / E))) :=
          (Real.sinh_arsinh _).symm
      _ ≤ Real.sinh (q t i - q t j) := Real.sinh_le_sinh.mpr ht
  exact ⟨ht, hsinh, sub_pos.mp (hδpos.trans_le ht)⟩

/-- Hyperbolic Calogero–Moser spatial ordering preservation (`Calogero.tex:163–166`) for the $A_n$
positive-root Hamiltonian with uniform coupling `g > 0`. -/
theorem calogeroMoser_spatial_ordering_of_energy_le {n : ℕ} {g E : ℝ} (hg : 0 < g)
    {q p : ℝ → EuclideanSpace ℝ (Fin (n + 1))} (hq : Continuous q)
    (hE : ∀ t, cmsHamiltonian
      (fun e : {e : Fin (n + 1) × Fin (n + 1) // e.1 < e.2} ↦ typeAPosRoot e.1.1 e.1.2)
      (fun _ ↦ g) calogeroMoserV (q t, p t) ≤ E)
    {t₀ : ℝ} (hinit : ∀ i j : Fin (n + 1), i < j → q t₀ j < q t₀ i) :
    ∀ t (i j : Fin (n + 1)), i < j →
      Real.arsinh (Real.sqrt (g / E)) ≤ q t i - q t j ∧ q t j < q t i := by
  intro t i j hij
  have hcont : Continuous (fun s ↦ q s i - q s j) :=
    ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp hq).sub
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).comp hq)
  have h := calogeroMoser_ordering_and_gap_of_energy_le
    (fun e : {e : Fin (n + 1) × Fin (n + 1) // e.1 < e.2} ↦ typeAPosRoot e.1.1 e.1.2)
    (fun _ ↦ hg.le) ⟨(i, j), hij⟩ rfl hg E hcont hE (hinit i j hij) t
  exact ⟨h.1, h.2.2⟩

/-! ### 2. Lax Pair Isospectrality & Asymptotic Momentum Equality (`Calogero.tex:169–173`) -/

/-- Equal power sums over a characteristic-zero field force equal elementary symmetric polynomials
by Newton's identities (`MvPolynomial.mul_esymm_eq_sum`). -/
theorem multiset_esymm_eq_of_power_sums_eq {K : Type*} [Field K] [CharZero K] {N : ℕ}
    {p1 p2 : Fin N → K} (hpow : ∀ k : ℕ, ∑ i : Fin N, p1 i ^ k = ∑ i : Fin N, p2 i ^ k) :
    ∀ k : ℕ, (Finset.univ.val.map p1).esymm k = (Finset.univ.val.map p2).esymm k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hnewton := MvPolynomial.mul_esymm_eq_sum (Fin N) K (m + 1)
      have hae1 := congrArg (MvPolynomial.aeval p1) hnewton
      have hae2 := congrArg (MvPolynomial.aeval p2) hnewton
      have hsum_eq :
          (MvPolynomial.aeval p1)
            (∑ a ∈ Finset.antidiagonal (m + 1) with a.1 < m + 1,
              (-1) ^ a.1 * MvPolynomial.esymm (Fin N) K a.1 * MvPolynomial.psum (Fin N) K a.2) =
          (MvPolynomial.aeval p2)
            (∑ a ∈ Finset.antidiagonal (m + 1) with a.1 < m + 1,
              (-1) ^ a.1 * MvPolynomial.esymm (Fin N) K a.1 *
                MvPolynomial.psum (Fin N) K a.2) := by
        simp only [map_sum, map_mul, map_pow, map_neg, map_one,
          MvPolynomial.aeval_esymm_eq_multiset_esymm]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [ih a.1 (Finset.mem_filter.mp ha).2]
        simp [MvPolynomial.psum, hpow a.2]
      have hmul : ((m + 1 : ℕ) : K) * (Finset.univ.val.map p1).esymm (m + 1) =
          ((m + 1 : ℕ) : K) * (Finset.univ.val.map p2).esymm (m + 1) := by
        simp only [map_mul, map_pow, map_neg, map_one, map_natCast,
          MvPolynomial.aeval_esymm_eq_multiset_esymm] at hae1 hae2
        rw [hae1, hae2, hsum_eq]
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)) hmul

/-- Equal power sums over a characteristic-zero field imply equal diagonal characteristic
polynomials and equal multisets of entries. -/
theorem charpoly_diagonal_eq_and_multiset_eq_of_power_sums_eq {K : Type*} [Field K] [CharZero K]
    {N : ℕ} {p1 p2 : Fin N → K}
    (hpow : ∀ k : ℕ, ∑ i : Fin N, p1 i ^ k = ∑ i : Fin N, p2 i ^ k) :
    (Matrix.diagonal p1).charpoly = (Matrix.diagonal p2).charpoly ∧
      Finset.univ.val.map p1 = Finset.univ.val.map p2 := by
  have hesymm := multiset_esymm_eq_of_power_sums_eq hpow
  have hprod : ((Finset.univ.val.map p1).map (fun t ↦ Polynomial.X - Polynomial.C t)).prod =
      ((Finset.univ.val.map p2).map (fun t ↦ Polynomial.X - Polynomial.C t)).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm]
    simp only [Multiset.card_map]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hesymm j]
  have hchar : ∀ p : Fin N → K, (Matrix.diagonal p).charpoly =
      ((Finset.univ.val.map p).map (fun t ↦ Polynomial.X - Polynomial.C t)).prod := fun p ↦ by
    rw [Matrix.charpoly_diagonal, Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  refine ⟨(hchar p1).trans (hprod.trans (hchar p2).symm), ?_⟩
  have hroots := congrArg Polynomial.roots hprod
  rwa [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at hroots

/-- Power traces of a complex Hermitian matrix equal the power sums of its real eigenvalues. -/
theorem trace_pow_isHermitian_eq_sum_eigenvalues {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (k : ℕ) :
    (A ^ k).trace = ∑ i : Fin N, (hA.eigenvalues i : ℂ) ^ k := by
  have hpow : A ^ k = Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
      (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) ^ k) := by
    conv_lhs => rw [hA.spectral_theorem, ← map_pow]
  rw [hpow, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have hunit : (star hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) *
      (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) = 1 := by
    simp
  simp [hunit, Matrix.diagonal_pow, Matrix.trace_diagonal]

/-- Along any Hermitian Lax pair `(L, M)` on `ℝ`, the characteristic polynomial, eigenvalue
multiset, and ordered eigenvalue spectrum of `L t` are time-independent. -/
theorem isospectral_of_isHermitian_isLaxPair {N : ℕ} {L M : ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hLM : ∀ t : ℝ, Matrix.IsLaxPairAt L M t) (hL : ∀ t : ℝ, (L t).IsHermitian)
    (t₁ t₂ : ℝ) :
    (L t₁).charpoly = (L t₂).charpoly ∧
      Finset.univ.val.map (hL t₁).eigenvalues = Finset.univ.val.map (hL t₂).eigenvalues ∧
      (hL t₁).eigenvalues = (hL t₂).eigenvalues := by
  have hpow : ∀ k : ℕ,
      ∑ i : Fin N, (hL t₁).eigenvalues i ^ k = ∑ i : Fin N, (hL t₂).eigenvalues i ^ k := by
    intro k
    have htr := Matrix.trace_pow_eq_of_isLaxPairOn convex_univ (fun t _ ↦ hLM t) k
      (Set.mem_univ t₁) (Set.mem_univ t₂)
    rw [trace_pow_isHermitian_eq_sum_eigenvalues (hL t₁) k,
      trace_pow_isHermitian_eq_sum_eigenvalues (hL t₂) k] at htr
    simpa [← Complex.ofReal_pow, ← Complex.ofReal_sum] using congrArg Complex.re htr
  obtain ⟨_, hmult⟩ := charpoly_diagonal_eq_and_multiset_eq_of_power_sums_eq hpow
  have hchar : (L t₁).charpoly = (L t₂).charpoly := by
    rw [(hL t₁).charpoly_eq, (hL t₂).charpoly_eq]
    simpa only [Finset.prod_eq_multiset_prod, Multiset.map_map, Function.comp_def,
      Complex.coe_algebraMap] using congrArg
      (fun m : Multiset ℝ ↦ (m.map (fun r : ℝ ↦ (Polynomial.X - Polynomial.C (r : ℂ)))).prod)
      hmult
  exact ⟨hchar, hmult, (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff _ _).mpr hchar⟩

/-- Along any Lax pair `(L, M)` on `ℝ` converging entrywise to `diagonal pMinus` as `t → -∞` and
`diagonal pPlus` as `t → +∞`, the asymptotic diagonal characteristic polynomials and momentum
multisets coincide (`Calogero.tex:169–173`). -/
theorem asymptotic_momenta_multiset_eq_of_isLaxPair {N : ℕ}
    {L M : ℝ → Matrix (Fin N) (Fin N) ℂ} (hLM : ∀ t : ℝ, Matrix.IsLaxPairAt L M t)
    {pMinus pPlus : Fin N → ℝ}
    (hBot : ∀ i j, Tendsto (fun t ↦ L t i j) atBot
      (𝓝 (Matrix.diagonal (fun k ↦ (pMinus k : ℂ)) i j)))
    (hTop : ∀ i j, Tendsto (fun t ↦ L t i j) atTop
      (𝓝 (Matrix.diagonal (fun k ↦ (pPlus k : ℂ)) i j))) :
    (Matrix.diagonal (fun i ↦ (pMinus i : ℂ))).charpoly =
      (Matrix.diagonal (fun i ↦ (pPlus i : ℂ))).charpoly ∧
      Finset.univ.val.map pMinus = Finset.univ.val.map pPlus := by
  have hLBot : Tendsto L atBot (𝓝 (Matrix.diagonal (fun k ↦ (pMinus k : ℂ)))) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hBot i j
  have hLTop : Tendsto L atTop (𝓝 (Matrix.diagonal (fun k ↦ (pPlus k : ℂ)))) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hTop i j
  have hpow : ∀ k : ℕ, ∑ i : Fin N, pMinus i ^ k = ∑ i : Fin N, pPlus i ^ k := by
    intro k
    have hcont : Continuous (fun A : Matrix (Fin N) (Fin N) ℂ ↦ (A ^ k).trace) := by
      have htr_eq : (fun A : Matrix (Fin N) (Fin N) ℂ ↦ (A ^ k).trace) =
          fun A ↦ ∑ i : Fin N, (A ^ k) i i := funext fun A ↦ rfl
      rw [htr_eq]
      fun_prop
    have htBot : Tendsto (fun t ↦ (L t ^ k).trace) atBot
        (𝓝 ((Matrix.diagonal (fun i ↦ (pMinus i : ℂ)) ^ k).trace)) :=
      (hcont.continuousAt.tendsto).comp hLBot
    have htTop : Tendsto (fun t ↦ (L t ^ k).trace) atTop
        (𝓝 ((Matrix.diagonal (fun i ↦ (pPlus i : ℂ)) ^ k).trace)) :=
      (hcont.continuousAt.tendsto).comp hLTop
    have heq : (fun t ↦ (L t ^ k).trace) = fun _ ↦ (L 0 ^ k).trace := funext fun t ↦
      Matrix.trace_pow_eq_of_isLaxPairOn convex_univ (fun s _ ↦ hLM s) k
        (Set.mem_univ t) (Set.mem_univ 0)
    rw [heq] at htBot htTop
    have htr : (Matrix.diagonal (fun i ↦ (pMinus i : ℂ)) ^ k).trace =
        (Matrix.diagonal (fun i ↦ (pPlus i : ℂ)) ^ k).trace :=
      (tendsto_nhds_unique htBot tendsto_const_nhds).trans
        (tendsto_nhds_unique htTop tendsto_const_nhds).symm
    simp only [Matrix.diagonal_pow, Matrix.trace_diagonal, Pi.pow_apply] at htr
    simpa [← Complex.ofReal_pow, ← Complex.ofReal_sum] using congrArg Complex.re htr
  obtain ⟨hchar, hmult⟩ := charpoly_diagonal_eq_and_multiset_eq_of_power_sums_eq hpow
  have hcharC := congrArg (Polynomial.map (algebraMap ℝ ℂ)) hchar
  simpa [Matrix.charpoly_diagonal, Polynomial.map_prod] using And.intro hcharC hmult

/-- Specialization of asymptotic momentum multiset conservation to the $A_n$ CMS Lax operator
`anLaxMatrix f g (q t) (p t)` when off-diagonal interactions decay asymptotically. -/
theorem anLaxMatrix_asymptotic_momenta_multiset_eq {n : ℕ} {f : ℝ → ℝ} {g : ℝ}
    {q p : ℝ → EuclideanSpace ℝ (Fin (n + 1))} {M : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hLM : ∀ t : ℝ, Matrix.IsLaxPairAt (fun s ↦ anLaxMatrix f g (q s) (p s)) M t)
    {pMinus pPlus : Fin (n + 1) → ℝ}
    (hpBot : ∀ i, Tendsto (fun t ↦ p t i) atBot (𝓝 (pMinus i)))
    (hpTop : ∀ i, Tendsto (fun t ↦ p t i) atTop (𝓝 (pPlus i)))
    (hfBot : ∀ i j, i ≠ j → Tendsto (fun t ↦ f (q t i - q t j)) atBot (𝓝 0))
    (hfTop : ∀ i j, i ≠ j → Tendsto (fun t ↦ f (q t i - q t j)) atTop (𝓝 0)) :
    Finset.univ.val.map pMinus = Finset.univ.val.map pPlus := by
  have hLim : ∀ (F : Filter ℝ) (pLim : Fin (n + 1) → ℝ),
      (∀ i, Tendsto (fun t ↦ p t i) F (𝓝 (pLim i))) →
      (∀ i j, i ≠ j → Tendsto (fun t ↦ f (q t i - q t j)) F (𝓝 0)) →
      ∀ i j, Tendsto (fun t ↦ anLaxMatrix f g (q t) (p t) i j) F
        (𝓝 (Matrix.diagonal (fun k ↦ (pLim k : ℂ)) i j)) := by
    intro F pLim hpF hfF i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp only [anLaxMatrix_lt _ _ _ _ hij, Matrix.diagonal_apply_ne _ hij.ne]
      simpa using
        (Complex.continuous_ofReal.continuousAt.tendsto.comp (hfF i j hij.ne)).const_mul
          (Complex.I * (Real.sqrt g : ℂ))
    · simp only [anLaxMatrix_diag, Matrix.diagonal_apply_eq]
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp (hpF i)
    · simp only [anLaxMatrix_gt _ _ _ _ hij, Matrix.diagonal_apply_ne _ hij.ne']
      simpa using
        (Complex.continuous_ofReal.continuousAt.tendsto.comp (hfF j i hij.ne)).const_mul
          (-Complex.I * (Real.sqrt g : ℂ))
  exact (asymptotic_momenta_multiset_eq_of_isLaxPair hLM
    (hLim atBot pMinus hpBot hfBot) (hLim atTop pPlus hpTop hfTop)).2

/-! ### 3. Asymptotic Velocity Ordering (`Calogero.tex:169–172`) -/

/-- If `y t < x t` for all `t : ℝ`, then the `t → -∞` asymptotic velocity of `x` cannot exceed
that of `y`. -/
theorem asymptotic_velocity_le_of_ordered {x y vx vy : ℝ → ℝ} {vxMinus vyMinus : ℝ}
    (hord : ∀ t, y t < x t) (hx : ∀ t, HasDerivAt x (vx t) t)
    (hy : ∀ t, HasDerivAt y (vy t) t) (hvx : Tendsto vx atBot (𝓝 vxMinus))
    (hvy : Tendsto vy atBot (𝓝 vyMinus)) :
    vxMinus ≤ vyMinus := by
  by_contra hnot
  rw [not_le] at hnot
  set ε : ℝ := (vxMinus - vyMinus) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hlt_diff : ε < vxMinus - vyMinus := by dsimp [ε]; linarith
  obtain ⟨T, hT⟩ := eventually_atBot.mp ((hvx.sub hvy).eventually (le_mem_nhds hlt_diff))
  set s : ℝ := T - ((x T - y T) + 1) / ε
  have hs_lt : s < T := by
    have hpos : 0 < ((x T - y T) + 1) / ε := div_pos (by linarith [hord T]) hε
    linarith
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ x t - y t) (fun t ↦ vx t - vy t)
    hs_lt (fun t _ ↦ ((hx t).sub (hy t)).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hx t).sub (hy t))
  have hTs : 0 < T - s := sub_pos.mpr hs_lt
  have h1 : ε * (T - s) ≤ (x T - y T) - (x s - y s) := by
    calc ε * (T - s) ≤ (vx c - vy c) * (T - s) :=
          mul_le_mul_of_nonneg_right (hT c hc.2.le) hTs.le
      _ = (x T - y T) - (x s - y s) := by rw [hslope, div_mul_cancel₀ _ hTs.ne']
  have h2 : ε * (T - s) = (x T - y T) + 1 := by
    have hs_eq : T - s = ((x T - y T) + 1) / ε := by dsimp [s]; ring
    rw [hs_eq, mul_div_cancel₀ _ hε.ne']
  linarith [hord s]

/-- If `y t < x t` for all `t : ℝ`, then the `t → +∞` asymptotic velocity of `x` is at least
that of `y`. -/
theorem asymptotic_velocity_ge_of_ordered {x y vx vy : ℝ → ℝ} {vxPlus vyPlus : ℝ}
    (hord : ∀ t, y t < x t) (hx : ∀ t, HasDerivAt x (vx t) t)
    (hy : ∀ t, HasDerivAt y (vy t) t) (hvx : Tendsto vx atTop (𝓝 vxPlus))
    (hvy : Tendsto vy atTop (𝓝 vyPlus)) :
    vyPlus ≤ vxPlus := by
  by_contra hnot
  rw [not_le] at hnot
  set ε : ℝ := (vyPlus - vxPlus) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hlt_diff : vxPlus - vyPlus < -ε := by dsimp [ε]; linarith
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((hvx.sub hvy).eventually (ge_mem_nhds hlt_diff))
  set s : ℝ := T + ((x T - y T) + 1) / ε
  have hT_lt : T < s := by
    have hpos : 0 < ((x T - y T) + 1) / ε := div_pos (by linarith [hord T]) hε
    linarith
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ x t - y t) (fun t ↦ vx t - vy t)
    hT_lt (fun t _ ↦ ((hx t).sub (hy t)).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hx t).sub (hy t))
  have hsT : 0 < s - T := sub_pos.mpr hT_lt
  have h1 : (x s - y s) - (x T - y T) ≤ -ε * (s - T) := by
    calc (x s - y s) - (x T - y T) = (vx c - vy c) * (s - T) := by
          rw [hslope, div_mul_cancel₀ _ hsT.ne']
      _ ≤ -ε * (s - T) := mul_le_mul_of_nonneg_right (hT c hc.1.le) hsT.le
  have h2 : ε * (s - T) = (x T - y T) + 1 := by
    have hs_eq : s - T = ((x T - y T) + 1) / ε := by dsimp [s]; ring
    rw [hs_eq, mul_div_cancel₀ _ hε.ne']
  linarith [hord s]

/-- Higher-charge asymptotic velocity ordering (`Calogero.tex:169–172`, repaired exponent `m - 1`):
along an ordered configuration `q t (i + 1) < q t i`, incoming velocities satisfy
`(pMinus i) ^ (m - 1) ≤ (pMinus (i + 1)) ^ (m - 1)` and outgoing velocities satisfy
`(pPlus (i + 1)) ^ (m - 1) ≤ (pPlus i) ^ (m - 1)` (strictly when distinct). -/
theorem asymptotic_higher_charge_velocity_ordering {n m : ℕ}
    {q : ℝ → EuclideanSpace ℝ (Fin (n + 1))} {v : ℝ → Fin (n + 1) → ℝ}
    {pMinus pPlus : Fin (n + 1) → ℝ}
    (hord : ∀ t (i : Fin n), q t i.succ < q t i.castSucc)
    (hderiv : ∀ t k, HasDerivAt (fun s ↦ q s k) (v t k) t)
    (hvBot : ∀ k, Tendsto (fun t ↦ v t k) atBot (𝓝 (pMinus k ^ (m - 1))))
    (hvTop : ∀ k, Tendsto (fun t ↦ v t k) atTop (𝓝 (pPlus k ^ (m - 1)))) :
    ∀ i : Fin n,
      pMinus i.castSucc ^ (m - 1) ≤ pMinus i.succ ^ (m - 1) ∧
        pPlus i.succ ^ (m - 1) ≤ pPlus i.castSucc ^ (m - 1) := by
  intro i
  exact ⟨asymptotic_velocity_le_of_ordered (fun t ↦ hord t i) (fun t ↦ hderiv t i.castSucc)
      (fun t ↦ hderiv t i.succ) (hvBot i.castSucc) (hvBot i.succ),
    asymptotic_velocity_ge_of_ordered (fun t ↦ hord t i) (fun t ↦ hderiv t i.castSucc)
      (fun t ↦ hderiv t i.succ) (hvTop i.castSucc) (hvTop i.succ)⟩

/-! ### 4. Two-Particle Polynomial Reduction & Exact Quadratures (`Calogero.tex:186–246`) -/

/-- Two-particle CMS Lax matrix (`Calogero.tex:84–91, 186–190`). -/
noncomputable def twoBodyLax (f : ℝ → ℝ) (g q p₁ p₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (p₁ : ℂ)
    | 0, 1 => Complex.I * (Real.sqrt g : ℂ) * (f q : ℂ)
    | 1, 0 => -Complex.I * (Real.sqrt g : ℂ) * (f q : ℂ)
    | 1, 1 => (p₂ : ℂ)

theorem twoBodyLax_def (f : ℝ → ℝ) (g q p₁ p₂ : ℝ) :
    twoBodyLax f g q p₁ p₂ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (p₁ : ℂ)
      | 0, 1 => Complex.I * (Real.sqrt g : ℂ) * (f q : ℂ)
      | 1, 0 => -Complex.I * (Real.sqrt g : ℂ) * (f q : ℂ)
      | 1, 1 => (p₂ : ℂ) := by rfl

@[simp] theorem twoBodyLax_zero_zero (f : ℝ → ℝ) (g q p₁ p₂ : ℝ) :
    twoBodyLax f g q p₁ p₂ 0 0 = (p₁ : ℂ) := by rfl

@[simp] theorem twoBodyLax_zero_one (f : ℝ → ℝ) (g q p₁ p₂ : ℝ) :
    twoBodyLax f g q p₁ p₂ 0 1 = Complex.I * (Real.sqrt g : ℂ) * (f q : ℂ) := by rfl

@[simp] theorem twoBodyLax_one_zero (f : ℝ → ℝ) (g q p₁ p₂ : ℝ) :
    twoBodyLax f g q p₁ p₂ 1 0 = -Complex.I * (Real.sqrt g : ℂ) * (f q : ℂ) := by rfl

@[simp] theorem twoBodyLax_one_one (f : ℝ → ℝ) (g q p₁ p₂ : ℝ) :
    twoBodyLax f g q p₁ p₂ 1 1 = (p₂ : ℂ) := by rfl

/-- `twoBodyLax` matches `anLaxMatrix` for `n = 1` (`Fin 2`). -/
theorem twoBodyLax_eq_anLaxMatrix (f : ℝ → ℝ) (g q₀ q₁ p₀ p₁ : ℝ) :
    twoBodyLax f g (q₀ - q₁) p₀ p₁ =
      anLaxMatrix f g (WithLp.toLp 2 ![q₀, q₁]) (WithLp.toLp 2 ![p₀, p₁]) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The `n`-th conserved charge `Q_n = (1/n) Re tr(L^n)` for the two-particle system
(`Calogero.tex:188–196`). -/
noncomputable def twoBodyQ (n : ℕ) (f : ℝ → ℝ) (g q p₁ p₂ : ℝ) : ℝ :=
  if n = 0 then 0 else (1 / (n : ℝ)) * ((twoBodyLax f g q p₁ p₂ ^ n).trace).re

theorem twoBodyQ_def (n : ℕ) (f : ℝ → ℝ) (g q p₁ p₂ : ℝ) :
    twoBodyQ n f g q p₁ p₂ =
      if n = 0 then 0 else (1 / (n : ℝ)) * ((twoBodyLax f g q p₁ p₂ ^ n).trace).re := by rfl

@[simp] theorem twoBodyQ_zero (f : ℝ → ℝ) (g q p₁ p₂ : ℝ) :
    twoBodyQ 0 f g q p₁ p₂ = 0 := by simp [twoBodyQ]

theorem twoBodyQ_succ (n : ℕ) (f : ℝ → ℝ) (g q p₁ p₂ : ℝ) :
    twoBodyQ (n + 1) f g q p₁ p₂ =
      (1 / ((n + 1 : ℕ) : ℝ)) * ((twoBodyLax f g q p₁ p₂ ^ (n + 1)).trace).re := by
  simp [twoBodyQ]

theorem twoBodyQ_eq_anCharge (n : ℕ) (f : ℝ → ℝ) (g q₀ q₁ p₀ p₁ : ℝ) :
    twoBodyQ n f g (q₀ - q₁) p₀ p₁ =
      anCharge (n := 1) f g n (WithLp.toLp 2 ![q₀, q₁], WithLp.toLp 2 ![p₀, p₁]) := by
  rw [twoBodyQ_def, anCharge_def, twoBodyLax_eq_anLaxMatrix]

@[simp] theorem twoBodyQ_one (f : ℝ → ℝ) (g q p₁ p₂ : ℝ) :
    twoBodyQ 1 f g q p₁ p₂ = p₁ + p₂ := by
  simp [twoBodyQ_succ, Matrix.trace, Fin.sum_univ_two]

@[simp] theorem twoBodyQ_two (f : ℝ → ℝ) {g : ℝ} (hg : 0 ≤ g) (q p₁ p₂ : ℝ) :
    twoBodyQ 2 f g q p₁ p₂ = (1 / 2 : ℝ) * (p₁ ^ 2 + p₂ ^ 2) + g * f q ^ 2 := by
  have hsq : Real.sqrt g * Real.sqrt g = g := Real.mul_self_sqrt hg
  rw [show (2 : ℕ) = 1 + 1 from rfl, twoBodyQ_succ, show (1 + 1 : ℕ) = 2 from rfl, sq]
  simp only [Nat.cast_ofNat, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
    twoBodyLax_zero_zero, twoBodyLax_zero_one, twoBodyLax_one_zero, twoBodyLax_one_one]
  have htr : ((p₁ : ℂ) * p₁ + Complex.I * (Real.sqrt g : ℂ) * (f q : ℂ) *
        (-Complex.I * (Real.sqrt g : ℂ) * (f q : ℂ))) +
      (-Complex.I * (Real.sqrt g : ℂ) * (f q : ℂ) * (Complex.I * (Real.sqrt g : ℂ) * (f q : ℂ)) +
        (p₂ : ℂ) * p₂) =
      ((p₁ ^ 2 + p₂ ^ 2 + 2 * (Real.sqrt g * Real.sqrt g) * f q ^ 2 : ℝ) : ℂ) := by
    push_cast; linear_combination -2 * (Real.sqrt g * f q : ℂ) ^ 2 * Complex.I_sq
  rw [htr, Complex.ofReal_re, hsq]; ring

@[simp] theorem twoBodyQ_three (f : ℝ → ℝ) {g : ℝ} (hg : 0 ≤ g) (q p₁ p₂ : ℝ) :
    twoBodyQ 3 f g q p₁ p₂ = (1 / 3 : ℝ) * (p₁ ^ 3 + p₂ ^ 3) + g * (p₁ + p₂) * f q ^ 2 := by
  have hsq : Real.sqrt g * Real.sqrt g = g := Real.mul_self_sqrt hg
  rw [show (3 : ℕ) = 2 + 1 from rfl, twoBodyQ_succ, show (2 + 1 : ℕ) = 3 from rfl,
    pow_succ, pow_two]
  simp only [Nat.cast_ofNat, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
    twoBodyLax_zero_zero, twoBodyLax_zero_one, twoBodyLax_one_zero, twoBodyLax_one_one]
  have htr : (((p₁ : ℂ) * p₁ + Complex.I * (Real.sqrt g : ℂ) * (f q : ℂ) *
          (-Complex.I * (Real.sqrt g : ℂ) * (f q : ℂ))) * p₁ +
        ((p₁ : ℂ) * (Complex.I * (Real.sqrt g : ℂ) * (f q : ℂ)) +
          Complex.I * (Real.sqrt g : ℂ) * (f q : ℂ) * p₂) *
            (-Complex.I * (Real.sqrt g : ℂ) * (f q : ℂ))) +
      (((-Complex.I * (Real.sqrt g : ℂ) * (f q : ℂ) * p₁ +
          (p₂ : ℂ) * (-Complex.I * (Real.sqrt g : ℂ) * (f q : ℂ))) *
          (Complex.I * (Real.sqrt g : ℂ) * (f q : ℂ))) +
        (-Complex.I * (Real.sqrt g : ℂ) * (f q : ℂ) * (Complex.I * (Real.sqrt g : ℂ) * (f q : ℂ)) +
          (p₂ : ℂ) * p₂) * p₂) =
      ((p₁ ^ 3 + p₂ ^ 3 + 3 * (Real.sqrt g * Real.sqrt g) * (p₁ + p₂) * f q ^ 2 : ℝ) : ℂ) := by
    push_cast; linear_combination -3 * (p₁ + p₂ : ℂ) * (Real.sqrt g * f q : ℂ) ^ 2 * Complex.I_sq
  rw [htr, Complex.ofReal_re, hsq]; ring

/-- Exponent `a_l` in the two-particle polynomial expansion `Q_n = ∑ c_l Q₁^{a_l} Q₂^{(n-a_l)/2}`
(`Calogero.tex:192–196`). -/
def twoBodyExpA (n l : ℕ) : ℕ :=
  if n % 2 = 1 then 2 * l + 1 else 2 * l

theorem twoBodyExpA_def (n l : ℕ) :
    twoBodyExpA n l = if n % 2 = 1 then 2 * l + 1 else 2 * l := by rfl

@[simp] theorem twoBodyExpA_of_odd {n : ℕ} (hn : n % 2 = 1) (l : ℕ) :
    twoBodyExpA n l = 2 * l + 1 := by simp [twoBodyExpA, hn]

@[simp] theorem twoBodyExpA_of_even {n : ℕ} (hn : n % 2 = 0) (l : ℕ) :
    twoBodyExpA n l = 2 * l := by simp [twoBodyExpA, hn]

/-- Closed-form polynomial coefficient `c_{n,l}` in the Waring/Newton representation of
`twoBodyQ n` (`Calogero.tex:192–196`). -/
noncomputable def twoBodyCoeff (n l : ℕ) : ℝ :=
  if n = 0 then 0
  else (2 / (n : ℝ)) * ∑ j ∈ Finset.Icc (n / 2 - l) (n / 2),
    (Nat.choose n (2 * j) : ℝ) * (Nat.choose j (n / 2 - l) : ℝ) *
      ((-1 : ℝ) ^ (j - (n / 2 - l))) / (2 : ℝ) ^ (n - 2 * (n / 2 - l))

theorem twoBodyCoeff_def (n l : ℕ) :
    twoBodyCoeff n l =
      if n = 0 then 0
      else (2 / (n : ℝ)) * ∑ j ∈ Finset.Icc (n / 2 - l) (n / 2),
        (Nat.choose n (2 * j) : ℝ) * (Nat.choose j (n / 2 - l) : ℝ) *
          ((-1 : ℝ) ^ (j - (n / 2 - l))) / (2 : ℝ) ^ (n - 2 * (n / 2 - l)) := by rfl

/-- Two-variable polynomial `∑_{l=0}^{⌊n/2⌋} c_{n,l} Q₁^{a_l} Q₂^{(n - a_l)/2}` representing the
two-particle conserved charge `Q_n` (`Calogero.tex:192–196`). -/
noncomputable def twoBodyPoly (n : ℕ) (Q₁ Q₂ : ℝ) : ℝ :=
  ∑ l ∈ Finset.range (n / 2 + 1),
    twoBodyCoeff n l * Q₁ ^ twoBodyExpA n l * Q₂ ^ ((n - twoBodyExpA n l) / 2)

theorem twoBodyPoly_def (n : ℕ) (Q₁ Q₂ : ℝ) :
    twoBodyPoly n Q₁ Q₂ =
      ∑ l ∈ Finset.range (n / 2 + 1),
        twoBodyCoeff n l * Q₁ ^ twoBodyExpA n l * Q₂ ^ ((n - twoBodyExpA n l) / 2) := by rfl

/-- Derivative `∂Q_n/∂Q_2 = (1/2) ∑_{l=0}^{⌊n/2⌋} c_{n,l} (n - a_l) Q₁^{a_l} Q₂^{(n-a_l)/2 - 1}`
(repaired exponent `(n - a_l)/2 - 1` vs. printed `(n - (a_l + 1))/2` in `Calogero.tex:216, 223`).
-/
noncomputable def twoBodyDPolyQ₂ (n : ℕ) (Q₁ Q₂ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ l ∈ Finset.range (n / 2 + 1),
    twoBodyCoeff n l * ((n : ℝ) - twoBodyExpA n l) *
      Q₁ ^ twoBodyExpA n l * Q₂ ^ ((n - twoBodyExpA n l) / 2 - 1)

theorem twoBodyDPolyQ₂_def (n : ℕ) (Q₁ Q₂ : ℝ) :
    twoBodyDPolyQ₂ n Q₁ Q₂ =
      (1 / 2 : ℝ) * ∑ l ∈ Finset.range (n / 2 + 1),
        twoBodyCoeff n l * ((n : ℝ) - twoBodyExpA n l) *
          Q₁ ^ twoBodyExpA n l * Q₂ ^ ((n - twoBodyExpA n l) / 2 - 1) := by rfl

private theorem matrix_fin2_cayley_hamilton (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A ^ 2 = A.trace • A - A.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace, Matrix.det_fin_two, sq, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem trace_pow_fin2_eq_roots_pow_sum {A : Matrix (Fin 2) (Fin 2) ℂ} {lam₁ lam₂ : ℂ}
    (hsum : lam₁ + lam₂ = A.trace) (hprod : lam₁ * lam₂ = A.det) (n : ℕ) :
    (A ^ n).trace = lam₁ ^ n + lam₂ ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Matrix.trace]; ring
  | one => simp [hsum]
  | more m ih0 ih1 =>
    have hpow : A ^ (m + 2) = A.trace • A ^ (m + 1) - A.det • A ^ m := by
      calc A ^ (m + 2) = A ^ m * A ^ 2 := by rw [← pow_add]
        _ = A ^ m * (A.trace • A - A.det • 1) := by rw [matrix_fin2_cayley_hamilton]
        _ = A.trace • A ^ (m + 1) - A.det • A ^ m := by
          rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, ← pow_succ]
    rw [hpow, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      ih0, ih1, ← hsum, ← hprod]
    ring

private theorem pow_add_sub_even_sum (α β : ℂ) (n : ℕ) :
    (α + β) ^ n + (α - β) ^ n =
      2 * ∑ j ∈ Finset.range (n / 2 + 1),
        (Nat.choose n (2 * j) : ℂ) * α ^ (n - 2 * j) * (β ^ 2) ^ j := by
  have h1 : (α + β) ^ n = ∑ k ∈ Finset.range (n + 1),
      (Nat.choose n k : ℂ) * α ^ (n - k) * β ^ k := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have h2 : (α - β) ^ n = ∑ k ∈ Finset.range (n + 1),
      (Nat.choose n k : ℂ) * α ^ (n - k) * (-β) ^ k := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h1, h2, ← Finset.sum_add_distrib]
  have hterm : (∑ k ∈ Finset.range (n + 1),
      ((Nat.choose n k : ℂ) * α ^ (n - k) * β ^ k +
        (Nat.choose n k : ℂ) * α ^ (n - k) * (-β) ^ k)) =
      ∑ k ∈ (Finset.range (n + 1)).filter Even,
        2 * ((Nat.choose n k : ℂ) * α ^ (n - k) * β ^ k) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases Nat.even_or_odd k with hev | ⟨m, rfl⟩
    · simp only [hev, ↓reduceIte, hev.neg_pow]; ring
    · have hodd : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one m)
      simp only [hodd, ↓reduceIte, (odd_two_mul_add_one m).neg_pow]; ring
  rw [hterm, ← Finset.mul_sum]
  congr 1; symm
  refine Finset.sum_bij (fun j _ ↦ 2 * j) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_filter, Finset.mem_range]; rw [Finset.mem_range] at hj
    exact ⟨by omega, even_two_mul j⟩
  · intro j₁ _ j₂ _ h; omega
  · intro k hk; rw [Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨m, rfl⟩ := hk.2
    exact ⟨m, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j _; rw [← pow_mul, mul_comm 2 j]

private theorem sum_range_sum_range_swap {M : Type*} [AddCommMonoid M]
    (m : ℕ) (f : ℕ → ℕ → M) :
    (∑ j ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (j + 1), f j r) =
      ∑ r ∈ Finset.range (m + 1), ∑ j ∈ Finset.Icc r m, f j r := by
  have hlhs : (∑ j ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (j + 1), f j r) =
      ∑ j ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (m + 1),
        if r ≤ j then f j r else 0 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [← Finset.sum_filter, show (Finset.range (m + 1)).filter (· ≤ j) = Finset.range (j + 1) by
      ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega]
  have hrhs : (∑ r ∈ Finset.range (m + 1), ∑ j ∈ Finset.Icc r m, f j r) =
      ∑ r ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
        if r ≤ j then f j r else 0 := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    rw [← Finset.sum_filter, show (Finset.range (m + 1)).filter (r ≤ ·) = Finset.Icc r m by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega]
  rw [hlhs, hrhs, Finset.sum_comm]

private theorem trace_pow_fin2_poly (A : Matrix (Fin 2) (Fin 2) ℂ) {Q₁ Q₂ : ℝ}
    (hT : A.trace = (Q₁ : ℂ)) (hD : A.det = ((Q₁ ^ 2 / 2 - Q₂ : ℝ) : ℂ)) (n : ℕ)
    (hn : 1 ≤ n) :
    ((A ^ n).trace).re / (n : ℝ) = twoBodyPoly n Q₁ Q₂ := by
  set disc : ℝ := 4 * Q₂ - Q₁ ^ 2
  set β : ℂ := if 0 ≤ disc then (Real.sqrt disc / 2 : ℝ) else Complex.I * (Real.sqrt (-disc) / 2)
  have hβsq : β ^ 2 = ((Q₂ - Q₁ ^ 2 / 4 : ℝ) : ℂ) := by
    by_cases hd : 0 ≤ disc
    · have hre : (Real.sqrt disc / 2) ^ 2 = Q₂ - Q₁ ^ 2 / 4 := by
        have hsq := Real.sq_sqrt hd; dsimp [disc] at hsq; linarith
      simp only [β, hd, ↓reduceIte, ← Complex.ofReal_pow, hre]
    · have hre : (Real.sqrt (-disc) / 2) ^ 2 = -(Q₂ - Q₁ ^ 2 / 4) := by
        have hsq := Real.sq_sqrt (by linarith [not_le.mp hd] : 0 ≤ -disc)
        dsimp [disc] at hsq; linarith
      simp only [β, hd, ↓reduceIte, mul_pow, Complex.I_sq, neg_one_mul]
      rw [show ((Real.sqrt (-disc) : ℂ) / 2) ^ 2 = ((Real.sqrt (-disc) / 2) ^ 2 : ℝ) by
        push_cast; ring, hre]
      push_cast; ring
  set α : ℂ := ((Q₁ / 2 : ℝ) : ℂ)
  have hsum : (α + β) + (α - β) = A.trace := by rw [hT]; dsimp [α]; push_cast; ring
  have hprod : (α + β) * (α - β) = A.det := by
    rw [hD, show (α + β) * (α - β) = α ^ 2 - β ^ 2 by ring, hβsq]
    dsimp [α]; push_cast; ring
  have htr := trace_pow_fin2_eq_roots_pow_sum hsum hprod n
  rw [pow_add_sub_even_sum α β n, hβsq] at htr
  have hre : ((A ^ n).trace).re =
      2 * ∑ j ∈ Finset.range (n / 2 + 1),
        (Nat.choose n (2 * j) : ℝ) * (Q₁ / 2) ^ (n - 2 * j) * (Q₂ - Q₁ ^ 2 / 4) ^ j := by
    have hcast : 2 * ∑ j ∈ Finset.range (n / 2 + 1),
          (Nat.choose n (2 * j) : ℂ) * α ^ (n - 2 * j) * ((Q₂ - Q₁ ^ 2 / 4 : ℝ) : ℂ) ^ j =
        ((2 * ∑ j ∈ Finset.range (n / 2 + 1),
          (Nat.choose n (2 * j) : ℝ) * (Q₁ / 2) ^ (n - 2 * j) *
            (Q₂ - Q₁ ^ 2 / 4) ^ j : ℝ) : ℂ) := by
      dsimp [α]; push_cast; rfl
    rw [htr, hcast, Complex.ofReal_re]
  rw [hre]
  have hexp : ∀ j ∈ Finset.range (n / 2 + 1),
      (Nat.choose n (2 * j) : ℝ) * (Q₁ / 2) ^ (n - 2 * j) * (Q₂ - Q₁ ^ 2 / 4) ^ j =
      ∑ r ∈ Finset.range (j + 1),
        ((Nat.choose n (2 * j) : ℝ) * (Nat.choose j r : ℝ) * ((-1 : ℝ) ^ (j - r)) /
          (2 : ℝ) ^ (n - 2 * r)) * Q₁ ^ (n - 2 * r) * Q₂ ^ r := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hpow : (Q₂ - Q₁ ^ 2 / 4) ^ j = ∑ r ∈ Finset.range (j + 1),
        (Nat.choose j r : ℝ) * Q₂ ^ r * (-Q₁ ^ 2 / 4) ^ (j - r) := by
      rw [sub_eq_add_neg, add_pow]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hpow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    have hq1 : (Q₁ / 2) ^ (n - 2 * j) * (-Q₁ ^ 2 / 4) ^ (j - r) =
        ((-1 : ℝ) ^ (j - r) / (2 : ℝ) ^ (n - 2 * r)) * Q₁ ^ (n - 2 * r) := by
      rw [show (-Q₁ ^ 2 / 4 : ℝ) = (-1 : ℝ) * (1 / 2) ^ 2 * Q₁ ^ 2 by ring,
        show (Q₁ / 2 : ℝ) = (1 / 2) * Q₁ by ring, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      have he1 : 2 * (j - r) + (n - 2 * j) = n - 2 * r := by omega
      calc ((1 / 2 : ℝ) ^ (n - 2 * j) * Q₁ ^ (n - 2 * j)) *
            ((-1 : ℝ) ^ (j - r) * (1 / 2 : ℝ) ^ (2 * (j - r)) * Q₁ ^ (2 * (j - r)))
          = (-1 : ℝ) ^ (j - r) * ((1 / 2 : ℝ) ^ (n - 2 * j) * (1 / 2 : ℝ) ^ (2 * (j - r))) *
              (Q₁ ^ (n - 2 * j) * Q₁ ^ (2 * (j - r))) := by ring
        _ = (-1 : ℝ) ^ (j - r) * (1 / 2 : ℝ) ^ (n - 2 * r) * Q₁ ^ (n - 2 * r) := by
            rw [← pow_add, ← pow_add, add_comm (n - 2 * j), he1]
        _ = ((-1 : ℝ) ^ (j - r) / (2 : ℝ) ^ (n - 2 * r)) * Q₁ ^ (n - 2 * r) := by
            rw [one_div, inv_pow]; ring
    calc (Nat.choose n (2 * j) : ℝ) * (Q₁ / 2) ^ (n - 2 * j) *
          ((Nat.choose j r : ℝ) * Q₂ ^ r * (-Q₁ ^ 2 / 4) ^ (j - r))
        = (Nat.choose n (2 * j) : ℝ) * (Nat.choose j r : ℝ) *
            ((Q₁ / 2) ^ (n - 2 * j) * (-Q₁ ^ 2 / 4) ^ (j - r)) * Q₂ ^ r := by ring
      _ = ((Nat.choose n (2 * j) : ℝ) * (Nat.choose j r : ℝ) * ((-1 : ℝ) ^ (j - r)) /
            (2 : ℝ) ^ (n - 2 * r)) * Q₁ ^ (n - 2 * r) * Q₂ ^ r := by rw [hq1]; ring
  rw [Finset.sum_congr rfl hexp, sum_range_sum_range_swap]
  have hswap_r :
      (2 * ∑ r ∈ Finset.range (n / 2 + 1), ∑ j ∈ Finset.Icc r (n / 2),
        ((Nat.choose n (2 * j) : ℝ) * (Nat.choose j r : ℝ) * ((-1 : ℝ) ^ (j - r)) /
          (2 : ℝ) ^ (n - 2 * r)) * Q₁ ^ (n - 2 * r) * Q₂ ^ r) / (n : ℝ) =
      ∑ r ∈ Finset.range (n / 2 + 1),
        ((2 / (n : ℝ)) * ∑ j ∈ Finset.Icc r (n / 2),
          (Nat.choose n (2 * j) : ℝ) * (Nat.choose j r : ℝ) * ((-1 : ℝ) ^ (j - r)) /
            (2 : ℝ) ^ (n - 2 * r)) * Q₁ ^ (n - 2 * r) * Q₂ ^ r := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
  rw [hswap_r]; symm; rw [twoBodyPoly_def, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  set l : ℕ := n / 2 + 1 - 1 - r
  have hl : n / 2 - l = r := by omega
  have hn0 : n ≠ 0 := by omega
  have hexpA : twoBodyExpA n l = n - 2 * r := by
    by_cases hmod : n % 2 = 1
    · rw [twoBodyExpA_of_odd hmod]; omega
    · rw [twoBodyExpA_of_even (by omega)]; omega
  have hdiv2 : (n - twoBodyExpA n l) / 2 = r := by omega
  rw [hdiv2, twoBodyCoeff_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hn0), hl, hexpA]

/-- Two-particle Waring/Newton polynomial representation (`Calogero.tex:192–196`): for `n ≥ 1` and
`g ≥ 0`, `twoBodyQ n f g q p₁ p₂` is a polynomial in `Q₁ = p₁ + p₂` and
`Q₂ = (p₁^2 + p₂^2)/2 + g f(q)^2`. -/
theorem twoBodyQ_eq_twoBodyPoly {n : ℕ} (hn : 1 ≤ n) (f : ℝ → ℝ) {g : ℝ} (hg : 0 ≤ g)
    (q p₁ p₂ : ℝ) :
    twoBodyQ n f g q p₁ p₂ =
      twoBodyPoly n (twoBodyQ 1 f g q p₁ p₂) (twoBodyQ 2 f g q p₁ p₂) := by
  have hn0 : n ≠ 0 := by omega
  have hT : (twoBodyLax f g q p₁ p₂).trace = ((p₁ + p₂ : ℝ) : ℂ) := by
    simp [Matrix.trace, Fin.sum_univ_two]
  have hD : (twoBodyLax f g q p₁ p₂).det =
      (((p₁ + p₂) ^ 2 / 2 - ((1 / 2 : ℝ) * (p₁ ^ 2 + p₂ ^ 2) + g * f q ^ 2) : ℝ) : ℂ) := by
    rw [Matrix.det_fin_two]
    simp only [twoBodyLax_zero_zero, twoBodyLax_zero_one, twoBodyLax_one_zero, twoBodyLax_one_one]
    have hsq : Real.sqrt g * Real.sqrt g = g := Real.mul_self_sqrt hg
    have he : (p₁ : ℂ) * p₂ - Complex.I * (Real.sqrt g : ℂ) * (f q : ℂ) *
        (-Complex.I * (Real.sqrt g : ℂ) * (f q : ℂ)) =
        ((p₁ * p₂ - (Real.sqrt g * Real.sqrt g) * f q ^ 2 : ℝ) : ℂ) := by
      push_cast; linear_combination (Real.sqrt g * f q : ℂ) ^ 2 * Complex.I_sq
    rw [he, hsq]; congr 1; ring
  rw [twoBodyQ_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hn0), one_div_mul_eq_div,
    trace_pow_fin2_poly (twoBodyLax f g q p₁ p₂) hT hD n hn, twoBodyQ_one, twoBodyQ_two f hg]

/-- At zero coupling `g = 0`, `twoBodyPoly n (x + y) ((x^2 + y^2) / 2) = (1 / n) * (x^n + y^n)`. -/
theorem twoBodyPoly_add_sq_div_two {n : ℕ} (hn : 1 ≤ n) (x y : ℝ) :
    twoBodyPoly n (x + y) ((x ^ 2 + y ^ 2) / 2) = (1 / (n : ℝ)) * (x ^ n + y ^ n) := by
  have h := twoBodyQ_eq_twoBodyPoly hn (fun _ ↦ 0) le_rfl 0 x y
  simp only [twoBodyQ_one, twoBodyQ_two (fun _ ↦ 0) le_rfl, mul_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h
  rw [show (1 / 2 : ℝ) * (x ^ 2 + y ^ 2) = (x ^ 2 + y ^ 2) / 2 by ring] at h
  rw [← h, twoBodyQ_def, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (by omega))]
  have hlax : twoBodyLax (fun _ ↦ 0) 0 0 x y = Matrix.diagonal fun i : Fin 2 ↦ ![(x : ℂ), y] i := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hlax, Matrix.diagonal_pow, Matrix.trace_diagonal]
  simp only [Pi.pow_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, Complex.ofReal_re]

/-- Solving the conserved two-particle momentum and energy equations (`Calogero.tex:200–211`)
determines `(p₁ - p₂)^2 = (p1Minus - p2Minus)^2 - 4 g V(q)`. -/
theorem twoBody_momenta_sq_sub {p₁ p₂ p1Minus p2Minus g Vq : ℝ}
    (hmom : p₁ + p₂ = p1Minus + p2Minus)
    (henergy : (p₁ ^ 2 + p₂ ^ 2) / 2 + g * Vq = (p1Minus ^ 2 + p2Minus ^ 2) / 2) :
    (p₁ - p₂) ^ 2 = (p1Minus - p2Minus) ^ 2 - 4 * g * Vq := by
  have hsq : (p₁ + p₂) ^ 2 = (p1Minus + p2Minus) ^ 2 := by rw [hmom]
  linarith

/-- Explicit branches for the two-particle momenta `p₁(t), p₂(t)` (`Calogero.tex:208–210`). -/
theorem twoBody_momenta_sol {p₁ p₂ p1Minus p2Minus g Vq : ℝ}
    (hmom : p₁ + p₂ = p1Minus + p2Minus)
    (henergy : (p₁ ^ 2 + p₂ ^ 2) / 2 + g * Vq = (p1Minus ^ 2 + p2Minus ^ 2) / 2) :
    0 ≤ (p1Minus - p2Minus) ^ 2 - 4 * g * Vq ∧
      ((p₁ = (p1Minus + p2Minus + Real.sqrt ((p1Minus - p2Minus) ^ 2 - 4 * g * Vq)) / 2 ∧
        p₂ = (p1Minus + p2Minus - Real.sqrt ((p1Minus - p2Minus) ^ 2 - 4 * g * Vq)) / 2) ∨
       (p₁ = (p1Minus + p2Minus - Real.sqrt ((p1Minus - p2Minus) ^ 2 - 4 * g * Vq)) / 2 ∧
        p₂ = (p1Minus + p2Minus + Real.sqrt ((p1Minus - p2Minus) ^ 2 - 4 * g * Vq)) / 2)) := by
  have hsq := twoBody_momenta_sq_sub hmom henergy
  have hnonneg : 0 ≤ (p1Minus - p2Minus) ^ 2 - 4 * g * Vq := by rw [← hsq]; exact sq_nonneg _
  refine ⟨hnonneg, ?_⟩
  have hsqrt : (p₁ - p₂) ^ 2 = Real.sqrt ((p1Minus - p2Minus) ^ 2 - 4 * g * Vq) ^ 2 := by
    rw [hsq, Real.sq_sqrt hnonneg]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsqrt with hd | hd
  · left; constructor <;> linarith
  · right; constructor <;> linarith

private theorem hasDerivAt_twoBodyPoly_comp (n : ℕ) (y C x : ℝ) :
    HasDerivAt (fun s ↦ twoBodyPoly n (s + y) ((s ^ 2 + y ^ 2) / 2 + C))
      ((∑ l ∈ Finset.range (n / 2 + 1),
          twoBodyCoeff n l * (twoBodyExpA n l : ℝ) * (x + y) ^ (twoBodyExpA n l - 1) *
            ((x ^ 2 + y ^ 2) / 2 + C) ^ ((n - twoBodyExpA n l) / 2)) +
        x * twoBodyDPolyQ₂ n (x + y) ((x ^ 2 + y ^ 2) / 2 + C)) x := by
  have hQ₁ : HasDerivAt (fun s ↦ s + y) 1 x := (hasDerivAt_id x).add_const y
  have hQ₂ : HasDerivAt (fun s ↦ (s ^ 2 + y ^ 2) / 2 + C) x x := by
    have hs := (((hasDerivAt_pow 2 x).add_const (y ^ 2)).div_const 2).add_const C
    refine hs.congr_deriv ?_; norm_num
  have hterm : ∀ l ∈ Finset.range (n / 2 + 1),
      HasDerivAt (fun s ↦ twoBodyCoeff n l * (s + y) ^ twoBodyExpA n l *
          ((s ^ 2 + y ^ 2) / 2 + C) ^ ((n - twoBodyExpA n l) / 2))
        (twoBodyCoeff n l * (twoBodyExpA n l : ℝ) * (x + y) ^ (twoBodyExpA n l - 1) *
            ((x ^ 2 + y ^ 2) / 2 + C) ^ ((n - twoBodyExpA n l) / 2) +
          x * ((1 / 2 : ℝ) * (twoBodyCoeff n l * ((n : ℝ) - twoBodyExpA n l) *
            (x + y) ^ twoBodyExpA n l *
            ((x ^ 2 + y ^ 2) / 2 + C) ^ ((n - twoBodyExpA n l) / 2 - 1)))) x := by
    intro l hl
    rw [Finset.mem_range] at hl
    have ha_le : twoBodyExpA n l ≤ n := by
      by_cases hmod : n % 2 = 1
      · rw [twoBodyExpA_of_odd hmod]; omega
      · rw [twoBodyExpA_of_even (by omega)]; omega
    have heven : 2 ∣ n - twoBodyExpA n l := by
      by_cases hmod : n % 2 = 1
      · rw [twoBodyExpA_of_odd hmod]; omega
      · rw [twoBodyExpA_of_even (by omega)]; omega
    have hhalf : (((n - twoBodyExpA n l) / 2 : ℕ) : ℝ) =
        (1 / 2 : ℝ) * ((n : ℝ) - twoBodyExpA n l) := by
      obtain ⟨k, hk⟩ := heven
      have hsub : ((n - twoBodyExpA n l : ℕ) : ℝ) = (n : ℝ) - twoBodyExpA n l :=
        Nat.cast_sub ha_le
      rw [hk, Nat.mul_div_right _ (by omega)]
      have hhk : (2 : ℝ) * (k : ℝ) = (n : ℝ) - twoBodyExpA n l := by
        simpa [Nat.cast_mul] using (congrArg (Nat.cast : ℕ → ℝ) hk).symm.trans hsub
      linarith
    have hp1 : HasDerivAt (fun s ↦ twoBodyCoeff n l * (s + y) ^ twoBodyExpA n l)
        (twoBodyCoeff n l * ((twoBodyExpA n l : ℝ) * (x + y) ^ (twoBodyExpA n l - 1) * 1)) x :=
      (hQ₁.fun_pow (twoBodyExpA n l)).const_mul (twoBodyCoeff n l)
    have hp2 : HasDerivAt (fun s ↦ ((s ^ 2 + y ^ 2) / 2 + C) ^ ((n - twoBodyExpA n l) / 2))
        ((((n - twoBodyExpA n l) / 2 : ℕ) : ℝ) *
          ((x ^ 2 + y ^ 2) / 2 + C) ^ ((n - twoBodyExpA n l) / 2 - 1) * x) x :=
      hQ₂.fun_pow ((n - twoBodyExpA n l) / 2)
    refine (hp1.fun_mul hp2).congr_deriv ?_
    rw [hhalf]; ring
  refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
  rw [Finset.sum_add_distrib, twoBodyDPolyQ₂_def]
  congr 1
  rw [← Finset.mul_sum, ← Finset.mul_sum]

/-- Partial derivatives of `twoBodyQ n f g q p₁ p₂` with respect to `p₁` and `p₂` differ by
`(p₂ - p₁) * twoBodyDPolyQ₂ n Q₁ Q₂` (`Calogero.tex:216`, repaired exponent). -/
theorem deriv_twoBodyQ_p₂_sub_p₁ {n : ℕ} (hn : 1 ≤ n) (f : ℝ → ℝ) {g : ℝ} (hg : 0 ≤ g)
    (q p₁ p₂ : ℝ) :
    deriv (fun y ↦ twoBodyQ n f g q p₁ y) p₂ - deriv (fun x ↦ twoBodyQ n f g q x p₂) p₁ =
      (p₂ - p₁) * twoBodyDPolyQ₂ n (twoBodyQ 1 f g q p₁ p₂) (twoBodyQ 2 f g q p₁ p₂) := by
  have heq1 : (fun x ↦ twoBodyQ n f g q x p₂) =
      fun x ↦ twoBodyPoly n (x + p₂) ((x ^ 2 + p₂ ^ 2) / 2 + g * f q ^ 2) := by
    ext x; rw [twoBodyQ_eq_twoBodyPoly hn f hg, twoBodyQ_one, twoBodyQ_two f hg]; congr 1; ring
  have heq2 : (fun y ↦ twoBodyQ n f g q p₁ y) =
      fun y ↦ twoBodyPoly n (y + p₁) ((y ^ 2 + p₁ ^ 2) / 2 + g * f q ^ 2) := by
    ext y; rw [twoBodyQ_eq_twoBodyPoly hn f hg, twoBodyQ_one, twoBodyQ_two f hg]; congr 1 <;> ring
  rw [heq1, heq2, (hasDerivAt_twoBodyPoly_comp n p₂ (g * f q ^ 2) p₁).deriv,
    (hasDerivAt_twoBodyPoly_comp n p₁ (g * f q ^ 2) p₂).deriv, twoBodyQ_one, twoBodyQ_two f hg,
    add_comm p₂ p₁, show (p₂ ^ 2 + p₁ ^ 2) / 2 + g * f q ^ 2 =
      (p₁ ^ 2 + p₂ ^ 2) / 2 + g * f q ^ 2 by ring,
    show (1 / 2 : ℝ) * (p₁ ^ 2 + p₂ ^ 2) + g * f q ^ 2 =
      (p₁ ^ 2 + p₂ ^ 2) / 2 + g * f q ^ 2 by ring]
  ring

/-- Along free asymptotes,
`(x - y) * twoBodyDPolyQ₂ n (x + y) ((x^2 + y^2) / 2) = x^(n-1) - y^(n-1)`. -/
theorem mul_twoBodyDPolyQ₂_eq {n : ℕ} (hn : 1 ≤ n) (x y : ℝ) :
    (x - y) * twoBodyDPolyQ₂ n (x + y) ((x ^ 2 + y ^ 2) / 2) = x ^ (n - 1) - y ^ (n - 1) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd : ∀ a b : ℝ,
      HasDerivAt (fun s ↦ twoBodyPoly n (s + b) ((s ^ 2 + b ^ 2) / 2)) (a ^ (n - 1)) a := by
    intro a b
    have hfun : (fun s ↦ twoBodyPoly n (s + b) ((s ^ 2 + b ^ 2) / 2)) =
        fun s ↦ (1 / (n : ℝ)) * (s ^ n + b ^ n) := funext fun s ↦ twoBodyPoly_add_sq_div_two hn s b
    rw [hfun]
    refine (((hasDerivAt_pow n a).add_const (b ^ n)).const_mul (1 / (n : ℝ))).congr_deriv ?_
    field_simp
  have hc1 := hasDerivAt_twoBodyPoly_comp n y 0 x
  have hc2 := hasDerivAt_twoBodyPoly_comp n x 0 y
  simp only [add_zero] at hc1 hc2
  have he1 := hc1.unique (hd x y)
  have he2 := hc2.unique (hd y x)
  rw [add_comm y x, show (y ^ 2 + x ^ 2) / 2 = (x ^ 2 + y ^ 2) / 2 by ring] at he2
  linarith

/-- Two-particle velocity difference identity (`Calogero.tex:216–223`, repaired exponent and
asymptotic constant `K = p1Minus^(n-1) - p2Minus^(n-1)`): along a conserved trajectory with
`p₂ - p₁ = σ √(k² - 4 g V(q))` (`k = p1Minus - p2Minus > 0`),
`∂Q_n/∂p₂ - ∂Q_n/∂p₁ = σ (p1Minus^(n-1) - p2Minus^(n-1)) √(1 - 4 g V(q) / k²)`. -/
theorem twoBodyQ_velocity_diff_eq {n : ℕ} (hn : 1 ≤ n) (f V : ℝ → ℝ) {g : ℝ} (hg : 0 ≤ g)
    {q p₁ p₂ p1Minus p2Minus σ : ℝ} (hfV : f q ^ 2 = V q)
    (hmom : p₁ + p₂ = p1Minus + p2Minus)
    (henergy : (p₁ ^ 2 + p₂ ^ 2) / 2 + g * V q = (p1Minus ^ 2 + p2Minus ^ 2) / 2)
    (hk : 0 < p1Minus - p2Minus)
    (hbranch : p₂ - p₁ = σ * Real.sqrt ((p1Minus - p2Minus) ^ 2 - 4 * g * V q)) :
    deriv (fun y ↦ twoBodyQ n f g q p₁ y) p₂ - deriv (fun x ↦ twoBodyQ n f g q x p₂) p₁ =
      σ * (p1Minus ^ (n - 1) - p2Minus ^ (n - 1)) *
        Real.sqrt (1 - 4 * g * V q / (p1Minus - p2Minus) ^ 2) := by
  set k : ℝ := p1Minus - p2Minus
  rw [deriv_twoBodyQ_p₂_sub_p₁ hn f hg, twoBodyQ_one, twoBodyQ_two f hg, hfV, hmom,
    show (1 / 2 : ℝ) * (p₁ ^ 2 + p₂ ^ 2) + g * V q = (p1Minus ^ 2 + p2Minus ^ 2) / 2 by linarith]
  have hD : twoBodyDPolyQ₂ n (p1Minus + p2Minus) ((p1Minus ^ 2 + p2Minus ^ 2) / 2) =
      (p1Minus ^ (n - 1) - p2Minus ^ (n - 1)) / k :=
    (eq_div_iff hk.ne').mpr <| by rw [mul_comm]; exact mul_twoBodyDPolyQ₂_eq hn p1Minus p2Minus
  have hsqrt : Real.sqrt (k ^ 2 - 4 * g * V q) = k * Real.sqrt (1 - 4 * g * V q / k ^ 2) := by
    rw [show k ^ 2 - 4 * g * V q = k ^ 2 * (1 - 4 * g * V q / k ^ 2) by field_simp [hk.ne'],
      Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk.le]
  rw [hD, hbranch, hsqrt]; field_simp [hk.ne']

/-- Exact Calogero quadrature primitive (`Calogero.tex:226`):
`t_C(q) = σ (1 / K) √(q² - 4 g / k²) + a`. -/
noncomputable def calogeroQuadrature (σ K g k a q : ℝ) : ℝ :=
  σ * (1 / K) * Real.sqrt (q ^ 2 - 4 * g / k ^ 2) + a

theorem calogeroQuadrature_def (σ K g k a q : ℝ) :
    calogeroQuadrature σ K g k a q = σ * (1 / K) * Real.sqrt (q ^ 2 - 4 * g / k ^ 2) + a := by rfl

/-- Exact Calogero–Moser quadrature primitive (`Calogero.tex:227`):
`t_CM(q) = σ (1 / K) log(cosh q + (1 / k) √(k² sinh² q - 4 g)) + a`. -/
noncomputable def calogeroMoserQuadrature (σ K g k a q : ℝ) : ℝ :=
  σ * (1 / K) * Real.log (Real.cosh q + (1 / k) * Real.sqrt (k ^ 2 * Real.sinh q ^ 2 - 4 * g)) +
    a

theorem calogeroMoserQuadrature_def (σ K g k a q : ℝ) :
    calogeroMoserQuadrature σ K g k a q =
      σ * (1 / K) *
        Real.log (Real.cosh q + (1 / k) * Real.sqrt (k ^ 2 * Real.sinh q ^ 2 - 4 * g)) + a := by
  rfl

/-- Differentiation of the Calogero quadrature (`Calogero.tex:220, 226`). -/
theorem hasDerivAt_calogeroQuadrature {σ K g k a q : ℝ} (hq : 0 < q) (hk : k ≠ 0)
    (hK : K ≠ 0) (hdom : 4 * g / k ^ 2 < q ^ 2) :
    HasDerivAt (calogeroQuadrature σ K g k a)
      (σ / (K * Real.sqrt (1 - 4 * g * calogeroV q / k ^ 2))) q := by
  have hpos : 0 < q ^ 2 - 4 * g / k ^ 2 := sub_pos.mpr hdom
  have harg : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 4 * g / k ^ 2) (2 * q) q := by
    simpa using (hasDerivAt_pow 2 q).sub_const (4 * g / k ^ 2)
  have hfn : calogeroQuadrature σ K g k a =
      fun x ↦ σ * (1 / K) * Real.sqrt (x ^ 2 - 4 * g / k ^ 2) + a :=
    funext fun x ↦ calogeroQuadrature_def σ K g k a x
  rw [hfn]
  refine (((harg.sqrt hpos.ne').const_mul (σ * (1 / K))).add_const a).congr_deriv ?_
  have hsq : Real.sqrt (q ^ 2 - 4 * g / k ^ 2) =
      q * Real.sqrt (1 - 4 * g * calogeroV q / k ^ 2) := by
    rw [show q ^ 2 - 4 * g / k ^ 2 = q ^ 2 * (1 - 4 * g * calogeroV q / k ^ 2) by
      simp only [calogeroV_apply]; field_simp [hq.ne', hk],
      Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq hq.le]
  have hsne : Real.sqrt (1 - 4 * g * calogeroV q / k ^ 2) ≠ 0 := fun h0 ↦
    (Real.sqrt_pos.mpr hpos).ne' (by rw [hsq, h0, mul_zero])
  rw [hsq]; field_simp [hq.ne', hK, hsne]

/-- Differentiation of the Calogero–Moser quadrature (`Calogero.tex:220, 227`). -/
theorem hasDerivAt_calogeroMoserQuadrature {σ K g k a q : ℝ} (hq : 0 < q) (hk : 0 < k)
    (hK : K ≠ 0) (hdom : 4 * g < k ^ 2 * Real.sinh q ^ 2) :
    HasDerivAt (calogeroMoserQuadrature σ K g k a)
      (σ / (K * Real.sqrt (1 - 4 * g * calogeroMoserV q / k ^ 2))) q := by
  have hin_pos : 0 < k ^ 2 * Real.sinh q ^ 2 - 4 * g := sub_pos.mpr hdom
  set R : ℝ := Real.sqrt (k ^ 2 * Real.sinh q ^ 2 - 4 * g)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hin_pos
  set u : ℝ := Real.cosh q + (1 / k) * R
  have hu_pos : 0 < u := add_pos (Real.cosh_pos q) (mul_pos (one_div_pos.mpr hk) hR_pos)
  have harg : HasDerivAt (fun x : ℝ ↦ k ^ 2 * Real.sinh x ^ 2 - 4 * g)
      (k ^ 2 * (2 * Real.sinh q * Real.cosh q)) q :=
    ((((Real.hasDerivAt_sinh q).pow 2).const_mul (k ^ 2)).sub_const (4 * g)).congr_deriv (by ring)
  have hu_deriv : HasDerivAt
      (fun x : ℝ ↦ Real.cosh x + (1 / k) * Real.sqrt (k ^ 2 * Real.sinh x ^ 2 - 4 * g))
      (Real.sinh q + (1 / k) * (k ^ 2 * (2 * Real.sinh q * Real.cosh q) / (2 * R))) q :=
    (Real.hasDerivAt_cosh q).fun_add ((harg.sqrt hin_pos.ne').const_mul (1 / k))
  have hfn : calogeroMoserQuadrature σ K g k a = fun x ↦ σ * (1 / K) * Real.log
      (Real.cosh x + (1 / k) * Real.sqrt (k ^ 2 * Real.sinh x ^ 2 - 4 * g)) + a :=
    funext fun x ↦ calogeroMoserQuadrature_def σ K g k a x
  rw [hfn]
  refine (((hu_deriv.log hu_pos.ne').const_mul (σ * (1 / K))).add_const a).congr_deriv ?_
  have hsinh_pos : 0 < Real.sinh q := Real.sinh_pos_iff.mpr hq
  have hR_eq : R = (k * Real.sinh q) * Real.sqrt (1 - 4 * g * calogeroMoserV q / k ^ 2) := by
    rw [show R = Real.sqrt (k ^ 2 * Real.sinh q ^ 2 - 4 * g) from rfl,
      show k ^ 2 * Real.sinh q ^ 2 - 4 * g =
        (k * Real.sinh q) ^ 2 * (1 - 4 * g * calogeroMoserV q / k ^ 2) by
        simp only [calogeroMoserV_apply]; field_simp [hk.ne', hsinh_pos.ne'],
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_pos hk hsinh_pos).le]
  have hsne : Real.sqrt (1 - 4 * g * calogeroMoserV q / k ^ 2) ≠ 0 := fun h0 ↦
    hR_pos.ne' (by rw [hR_eq, h0, mul_zero])
  have hnum : Real.sinh q + (1 / k) * (k ^ 2 * (2 * Real.sinh q * Real.cosh q) / (2 * R)) =
      (k * Real.sinh q / R) * u := by
    dsimp [u]; field_simp [hk.ne', hR_pos.ne']; ring
  rw [hnum, mul_div_cancel_right₀ _ hu_pos.ne', hR_eq]
  field_simp [hk.ne', hK, hsinh_pos.ne', hsne]

/-- Asymptotic linear behavior of `calogeroQuadrature` (`Calogero.tex:235`). -/
theorem tendsto_calogeroQuadrature_asymptote {σ K g k a : ℝ} (hK : K ≠ 0) :
    Tendsto (fun q ↦ K * (calogeroQuadrature σ K g k a q - a) - σ * q) atTop (𝓝 0) := by
  have heq : (fun q ↦ K * (calogeroQuadrature σ K g k a q - a) - σ * q) =
      fun q ↦ σ * (Real.sqrt (q ^ 2 - 4 * g / k ^ 2) - q) := by
    ext q; simp only [calogeroQuadrature_def]; field_simp [hK]; ring
  rw [heq]
  have hev : (fun q : ℝ ↦ Real.sqrt (q ^ 2 - 4 * g / k ^ 2) - q) =ᶠ[atTop]
      fun q ↦ (-4 * g / k ^ 2) / (Real.sqrt (q ^ 2 - 4 * g / k ^ 2) + q) := by
    filter_upwards [eventually_gt_atTop (max 1 (Real.sqrt (|4 * g / k ^ 2| + 1)))] with q hq
    have hqpos : 0 < q := lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) hq.le)
    have hqsq : 4 * g / k ^ 2 < q ^ 2 := by
      have h2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (|4 * g / k ^ 2| + 1)])
        (lt_of_le_of_lt (le_max_right _ _) hq)
      rw [Real.sq_sqrt (by positivity)] at h2; linarith [le_abs_self (4 * g / k ^ 2)]
    have hdenom : 0 < Real.sqrt (q ^ 2 - 4 * g / k ^ 2) + q :=
      add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hqpos
    field_simp [hdenom.ne']
    rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (by linarith)]; ring
  have hden : Tendsto (fun q : ℝ ↦ Real.sqrt (q ^ 2 - 4 * g / k ^ 2) + q) atTop atTop :=
    tendsto_atTop_mono (fun q ↦ le_add_of_nonneg_left (Real.sqrt_nonneg _)) tendsto_id
  have hroot : Tendsto (fun q : ℝ ↦ Real.sqrt (q ^ 2 - 4 * g / k ^ 2) - q) atTop (𝓝 0) :=
    Tendsto.congr' hev.symm (by simpa using tendsto_const_nhds.div_atTop hden)
  simpa using hroot.const_mul σ

/-- Asymptotic linear behavior of `calogeroMoserQuadrature` (`Calogero.tex:235`). -/
theorem tendsto_calogeroMoserQuadrature_asymptote {σ K g k a : ℝ} (hK : K ≠ 0) (hk : 0 < k) :
    Tendsto (fun q ↦ K * (calogeroMoserQuadrature σ K g k a q - a) - σ * q) atTop (𝓝 0) := by
  have heq : (fun q ↦ K * (calogeroMoserQuadrature σ K g k a q - a) - σ * q) =
      fun q ↦ σ * (Real.log (Real.cosh q +
        (1 / k) * Real.sqrt (k ^ 2 * Real.sinh q ^ 2 - 4 * g)) - q) := by
    ext q; simp only [calogeroMoserQuadrature_def]; field_simp [hK]; ring
  rw [heq]
  have hrew : (fun q : ℝ ↦ Real.log (Real.cosh q +
        (1 / k) * Real.sqrt (k ^ 2 * Real.sinh q ^ 2 - 4 * g)) - q) =ᶠ[atTop]
      fun q ↦ Real.log ((1 + Real.exp (-2 * q)) / 2 +
        Real.sqrt (((1 - Real.exp (-2 * q)) / 2) ^ 2 - 4 * g / (k ^ 2 * Real.exp (2 * q)))) := by
    filter_upwards [eventually_gt_atTop 0] with q _
    have h1 : Real.exp q * Real.exp (-q) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h2 : Real.exp (-q) * Real.exp (-q) = Real.exp (-2 * q) := by
      rw [← Real.exp_add]; congr 1; ring
    have hc : Real.cosh q * Real.exp (-q) = (1 + Real.exp (-2 * q)) / 2 := by
      rw [Real.cosh_eq]; linarith
    have hs : Real.sinh q * Real.exp (-q) = (1 - Real.exp (-2 * q)) / 2 := by
      rw [Real.sinh_eq]; linarith
    have hexp2 : Real.exp (2 * q) * Real.exp (-q) ^ 2 = 1 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, show 2 * q + (-q + -q) = 0 by ring, Real.exp_zero]
    have hr : ((1 / k) * Real.sqrt (k ^ 2 * Real.sinh q ^ 2 - 4 * g)) * Real.exp (-q) =
        Real.sqrt (((1 - Real.exp (-2 * q)) / 2) ^ 2 - 4 * g / (k ^ 2 * Real.exp (2 * q))) := by
      have hfac : (1 / k) * Real.exp (-q) = Real.sqrt (1 / (k ^ 2 * Real.exp (2 * q))) := by
        rw [← Real.sqrt_sq (mul_pos (one_div_pos.mpr hk) (Real.exp_pos (-q))).le]
        congr 1
        rw [mul_pow, one_div_pow, div_mul_eq_mul_div, one_mul,
          div_eq_div_iff (pow_ne_zero 2 hk.ne') (by positivity), one_mul]
        calc Real.exp (-q) ^ 2 * (k ^ 2 * Real.exp (2 * q))
            = k ^ 2 * (Real.exp (2 * q) * Real.exp (-q) ^ 2) := by ring
          _ = k ^ 2 := by rw [hexp2, mul_one]
      calc ((1 / k) * Real.sqrt (k ^ 2 * Real.sinh q ^ 2 - 4 * g)) * Real.exp (-q)
          = ((1 / k) * Real.exp (-q)) * Real.sqrt (k ^ 2 * Real.sinh q ^ 2 - 4 * g) := by ring
        _ = Real.sqrt ((1 / (k ^ 2 * Real.exp (2 * q))) * (k ^ 2 * Real.sinh q ^ 2 - 4 * g)) := by
            rw [hfac, ← Real.sqrt_mul (by positivity)]
        _ = Real.sqrt (((1 - Real.exp (-2 * q)) / 2) ^ 2 -
              4 * g / (k ^ 2 * Real.exp (2 * q))) := by
            congr 1; rw [← hs]
            have hexp_inv : Real.sinh q ^ 2 / Real.exp (2 * q) =
                (Real.sinh q * Real.exp (-q)) ^ 2 := by
              rw [div_eq_iff (Real.exp_pos (2 * q)).ne', mul_pow, mul_assoc,
                mul_comm (Real.exp (-q) ^ 2), hexp2, mul_one]
            rw [← hexp_inv]; field_simp [hk.ne', (Real.exp_pos (2 * q)).ne']
    have harg_pos : 0 < Real.cosh q + (1 / k) * Real.sqrt (k ^ 2 * Real.sinh q ^ 2 - 4 * g) :=
      add_pos_of_pos_of_nonneg (Real.cosh_pos q)
        (mul_nonneg (one_div_nonneg.mpr hk.le) (Real.sqrt_nonneg _))
    have hmul : (Real.cosh q + (1 / k) * Real.sqrt (k ^ 2 * Real.sinh q ^ 2 - 4 * g)) *
          Real.exp (-q) =
        (1 + Real.exp (-2 * q)) / 2 +
          Real.sqrt (((1 - Real.exp (-2 * q)) / 2) ^ 2 - 4 * g / (k ^ 2 * Real.exp (2 * q))) := by
      rw [add_mul, hc, hr]
    rw [← hmul, Real.log_mul harg_pos.ne' (Real.exp_pos (-q)).ne', Real.log_exp]; ring
  have hexp_neg : Tendsto (fun q : ℝ ↦ Real.exp (-2 * q)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have hexp_pos : Tendsto (fun q : ℝ ↦ Real.exp (2 * q)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num))
  have ht1 : Tendsto (fun q : ℝ ↦ (1 + Real.exp (-2 * q)) / 2) atTop (𝓝 (1 / 2)) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).add hexp_neg).div_const (2 : ℝ)
    rwa [show ((1 : ℝ) + 0) / 2 = 1 / 2 by norm_num] at h
  have ht2 : Tendsto (fun q : ℝ ↦
      Real.sqrt (((1 - Real.exp (-2 * q)) / 2) ^ 2 - 4 * g / (k ^ 2 * Real.exp (2 * q))))
      atTop (𝓝 (1 / 2)) := by
    have hsub1 := (((tendsto_const_nhds (x := (1 : ℝ))).sub hexp_neg).div_const (2 : ℝ)).pow 2
    have hsub2 : Tendsto (fun q : ℝ ↦ 4 * g / (k ^ 2 * Real.exp (2 * q))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hexp_pos.const_mul_atTop (sq_pos_of_pos hk))
    have hlim := (hsub1.sub hsub2).sqrt
    rwa [show Real.sqrt (((1 - (0 : ℝ)) / 2) ^ 2 - 0) = 1 / 2 by
      rw [sub_zero, sub_zero, Real.sqrt_sq (by norm_num)]] at hlim
  have hlog : Tendsto (fun q : ℝ ↦ Real.log (Real.cosh q +
        (1 / k) * Real.sqrt (k ^ 2 * Real.sinh q ^ 2 - 4 * g)) - q) atTop (𝓝 0) :=
    Tendsto.congr' hrew.symm <| by
      rw [show (0 : ℝ) = Real.log ((1 / 2 : ℝ) + 1 / 2) by norm_num]
      exact (Real.continuousAt_log (by norm_num)).tendsto.comp (ht1.add ht2)
  simpa using hlog.const_mul σ

/-- Turning-point matching and zero two-particle phase shifts for the Calogero model
(`Calogero.tex:231, 243`). -/
theorem calogero_turning_point_match {K g k aMinus aPlus q₀ q1Minus q2Minus q1Plus q2Plus δ₁ δ₂ : ℝ}
    (hturn : q₀ ^ 2 = 4 * g / k ^ 2)
    (hmatch : calogeroQuadrature (-1) K g k aMinus q₀ = calogeroQuadrature 1 K g k aPlus q₀)
    (hasymBot : K * aMinus = q2Minus - q1Minus) (hasymTop : K * aPlus = q1Plus - q2Plus)
    (hδ₁ : δ₁ = q1Plus - q2Minus) (hδ₂ : δ₂ = q2Plus - q1Minus) (hcom : δ₁ + δ₂ = 0) :
    aMinus = aPlus ∧ δ₁ = 0 ∧ δ₂ = 0 := by
  have ha : aMinus = aPlus := by
    simp only [calogeroQuadrature_def, hturn, sub_self, Real.sqrt_zero, mul_zero,
      zero_add] at hmatch
    exact hmatch
  have hdiff : K * aMinus - K * aPlus = δ₂ - δ₁ := by rw [hasymBot, hasymTop, hδ₁, hδ₂]; ring
  have hsub : K * aMinus - K * aPlus = 0 := by rw [ha, sub_self]
  exact ⟨ha, by linarith, by linarith⟩

/-- Turning-point matching and two-particle phase shifts
`δ₂^{CM} = -δ₁^{CM} = (1/2) log(1 + 4g / k²)` for the Calogero–Moser model
(`Calogero.tex:231, 244`). -/
theorem calogeroMoser_turning_point_match
    {K g k aMinus aPlus q₀ q1Minus q2Minus q1Plus q2Plus δ₁ δ₂ : ℝ}
    (hk : 0 < k) (hK : K ≠ 0) (hturn : k ^ 2 * Real.sinh q₀ ^ 2 = 4 * g)
    (hmatch : calogeroMoserQuadrature (-1) K g k aMinus q₀ =
      calogeroMoserQuadrature 1 K g k aPlus q₀)
    (hasymBot : K * aMinus = q2Minus - q1Minus) (hasymTop : K * aPlus = q1Plus - q2Plus)
    (hδ₁ : δ₁ = q1Plus - q2Minus) (hδ₂ : δ₂ = q2Plus - q1Minus) (hcom : δ₁ + δ₂ = 0) :
    aMinus - aPlus = (2 * Real.log (Real.cosh q₀)) / K ∧
      aMinus = (1 / K) * Real.log (1 + 4 * g / k ^ 2) + aPlus ∧
      δ₂ = (1 / 2 : ℝ) * Real.log (1 + 4 * g / k ^ 2) ∧
      δ₁ = -(1 / 2 : ℝ) * Real.log (1 + 4 * g / k ^ 2) := by
  have hcosh : Real.cosh q₀ ^ 2 = 1 + 4 * g / k ^ 2 := by
    have h1 := Real.cosh_sq_sub_sinh_sq q₀
    rw [mul_comm] at hturn
    have hsinh : Real.sinh q₀ ^ 2 = 4 * g / k ^ 2 := (eq_div_iff (sq_pos_of_pos hk).ne').mpr hturn
    linarith
  have hlog_eq : 2 * Real.log (Real.cosh q₀) = Real.log (1 + 4 * g / k ^ 2) := by
    rw [← hcosh, Real.log_pow, Nat.cast_ofNat]
  simp only [calogeroMoserQuadrature_def, hturn, sub_self, Real.sqrt_zero, mul_zero,
    add_zero] at hmatch
  have ha1 : aMinus - aPlus = (2 * Real.log (Real.cosh q₀)) / K := by
    field_simp [hK] at hmatch ⊢; linarith
  have ha2 : aMinus = (1 / K) * Real.log (1 + 4 * g / k ^ 2) + aPlus := by
    rw [← hlog_eq]
    linarith [ha1, show (1 / K) * (2 * Real.log (Real.cosh q₀)) =
      2 * Real.log (Real.cosh q₀) / K by ring]
  have hδdiff : δ₂ - δ₁ = Real.log (1 + 4 * g / k ^ 2) := by
    have h1 : K * (aMinus - aPlus) = Real.log (1 + 4 * g / k ^ 2) := by
      rw [ha1, ← hlog_eq]; field_simp [hK]
    have h2 : K * aMinus - K * aPlus = δ₂ - δ₁ := by rw [hasymBot, hasymTop, hδ₁, hδ₂]; ring
    linarith
  refine ⟨ha1, ha2, by linarith, by linarith⟩

/-! ### 5. Two-Particle & Multi-Particle Phase-Shift Formulas (`Calogero.tex:178–185`) -/

/-- Two-particle Calogero phase shift `Δ_{ij}^C = 0` (`Calogero.tex:178`). -/
def twoParticleShiftC : ℝ := 0

theorem twoParticleShiftC_def : twoParticleShiftC = 0 := by rfl

/-- Two-particle Calogero–Moser phase shift `Δ_{ij}^{CM} = (1/2) log(1 + 4g / (pᵢ - pⱼ)²)`
(`Calogero.tex:178`). -/
noncomputable def twoParticleShiftCM (g pᵢ pⱼ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 + 4 * g / (pᵢ - pⱼ) ^ 2)

theorem twoParticleShiftCM_def (g pᵢ pⱼ : ℝ) :
    twoParticleShiftCM g pᵢ pⱼ = (1 / 2 : ℝ) * Real.log (1 + 4 * g / (pᵢ - pⱼ) ^ 2) := by rfl

/-- Symmetry of the two-particle Calogero–Moser phase shift in the momenta `pᵢ, pⱼ`. -/
theorem twoParticleShiftCM_symm (g pᵢ pⱼ : ℝ) :
    twoParticleShiftCM g pᵢ pⱼ = twoParticleShiftCM g pⱼ pᵢ := by
  simp only [twoParticleShiftCM_def]; rw [sub_sq_comm]

/-- Nonnegativity of `twoParticleShiftCM` for repulsive coupling `0 ≤ g` and `pᵢ ≠ pⱼ`. -/
theorem twoParticleShiftCM_nonneg {g pᵢ pⱼ : ℝ} (hg : 0 ≤ g) (hne : pᵢ ≠ pⱼ) :
    0 ≤ twoParticleShiftCM g pᵢ pⱼ := by
  rw [twoParticleShiftCM_def]
  have h1 : 1 ≤ 1 + 4 * g / (pᵢ - pⱼ) ^ 2 := by
    linarith [div_nonneg (by positivity : 0 ≤ 4 * g)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)).le]
  exact mul_nonneg (by positivity) (Real.log_nonneg h1)

/-- Strict positivity of `twoParticleShiftCM` for `0 < g` and distinct momenta `pᵢ ≠ pⱼ`. -/
theorem twoParticleShiftCM_pos {g pᵢ pⱼ : ℝ} (hg : 0 < g) (hne : pᵢ ≠ pⱼ) :
    0 < twoParticleShiftCM g pᵢ pⱼ := by
  rw [twoParticleShiftCM_def]
  have h1 : 1 < 1 + 4 * g / (pᵢ - pⱼ) ^ 2 := by
    linarith [div_pos (by positivity : 0 < 4 * g) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))]
  exact mul_pos (by positivity) (Real.log_pos h1)

/-- Diagonal singularity of the two-particle Calogero–Moser phase shift (`Calogero.tex:178,
477–483`, diagonal entries marked `★`): `Δ_{ij}^{CM} → +∞` as `pⱼ → pᵢ` with `pⱼ ≠ pᵢ`. -/
theorem tendsto_twoParticleShiftCM_atTop {g : ℝ} (hg : 0 < g) (pᵢ : ℝ) :
    Tendsto (fun pⱼ ↦ twoParticleShiftCM g pᵢ pⱼ) (𝓝[≠] pᵢ) atTop := by
  have hcont : Continuous (fun pⱼ : ℝ ↦ (pᵢ - pⱼ) ^ 2) :=
    (continuous_const.sub continuous_id).pow 2
  have hsq0 : Tendsto (fun pⱼ : ℝ ↦ (pᵢ - pⱼ) ^ 2) (𝓝[≠] pᵢ) (𝓝 0) := by
    rw [show (0 : ℝ) = (pᵢ - pᵢ) ^ 2 by ring]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hsq : Tendsto (fun pⱼ : ℝ ↦ (pᵢ - pⱼ) ^ 2) (𝓝[≠] pᵢ) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hsq0, eventually_nhdsWithin_of_forall fun pⱼ hpⱼ ↦
      sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hpⱼ))⟩
  have hinv : Tendsto (fun pⱼ : ℝ ↦ ((pᵢ - pⱼ) ^ 2)⁻¹) (𝓝[≠] pᵢ) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsq
  have hdiv : Tendsto (fun pⱼ : ℝ ↦ 4 * g / (pᵢ - pⱼ) ^ 2) (𝓝[≠] pᵢ) atTop := by
    simpa only [div_eq_mul_inv] using hinv.const_mul_atTop (by positivity : 0 < 4 * g)
  have hlog : Tendsto (fun pⱼ : ℝ ↦ Real.log (1 + 4 * g / (pᵢ - pⱼ) ^ 2)) (𝓝[≠] pᵢ) atTop :=
    Real.tendsto_log_atTop.comp ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop hdiv)
  simpa only [twoParticleShiftCM_def] using hlog.const_mul_atTop (by positivity : (0 : ℝ) < 1 / 2)

/-- Multi-particle overall phase shift for an $H = Q_m$ scattering theory (`Calogero.tex:182`):
`δᵢ^m = ∑ j, sign((pᵢ⁻)^{m-1} - (pⱼ⁻)^{m-1}) Δ_{ij}`. -/
noncomputable def overallPhaseShift {N : ℕ} (m : ℕ) (Δ : Fin N → Fin N → ℝ)
    (p : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j : Fin N,
    (if p i ^ (m - 1) > p j ^ (m - 1) then (1 : ℝ)
      else if p i ^ (m - 1) < p j ^ (m - 1) then -1 else 0) * Δ i j

theorem overallPhaseShift_def {N : ℕ} (m : ℕ) (Δ : Fin N → Fin N → ℝ)
    (p : Fin N → ℝ) (i : Fin N) :
    overallPhaseShift m Δ p i =
      ∑ j : Fin N,
        (if p i ^ (m - 1) > p j ^ (m - 1) then (1 : ℝ)
          else if p i ^ (m - 1) < p j ^ (m - 1) then -1 else 0) * Δ i j := by rfl

/-- `overallPhaseShift` excludes the diagonal term `j = i` (`Calogero.tex:182`). -/
theorem overallPhaseShift_eq_sum_erase {N : ℕ} (m : ℕ) (Δ : Fin N → Fin N → ℝ)
    (p : Fin N → ℝ) (i : Fin N) :
    overallPhaseShift m Δ p i =
      ∑ j ∈ Finset.univ.erase i,
        (if p i ^ (m - 1) > p j ^ (m - 1) then (1 : ℝ)
          else if p i ^ (m - 1) < p j ^ (m - 1) then -1 else 0) * Δ i j := by
  rw [overallPhaseShift_def, ← Finset.univ.add_sum_erase _ (Finset.mem_univ i)]
  have hdiag :
      (if p i ^ (m - 1) > p i ^ (m - 1) then (1 : ℝ)
        else if p i ^ (m - 1) < p i ^ (m - 1) then -1 else 0) * Δ i i = 0 := by
    simp
  rw [hdiag, zero_add]

/-- `overallPhaseShift` depends only on off-diagonal entries `Δ i j` (`i ≠ j`). -/
theorem overallPhaseShift_congr_offDiag {N : ℕ} (m : ℕ) {Δ₁ Δ₂ : Fin N → Fin N → ℝ}
    (hΔ : ∀ i j, i ≠ j → Δ₁ i j = Δ₂ i j) (p : Fin N → ℝ) (i : Fin N) :
    overallPhaseShift m Δ₁ p i = overallPhaseShift m Δ₂ p i := by
  rw [overallPhaseShift_eq_sum_erase, overallPhaseShift_eq_sum_erase]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [hΔ i j (Finset.ne_of_mem_erase hj).symm]

/-- Total phase shift vanishes (`∑ i, δᵢ^m = 0`) for every symmetric two-particle shift matrix `Δ`.
-/
theorem sum_overallPhaseShift_eq_zero {N : ℕ} (m : ℕ) {Δ : Fin N → Fin N → ℝ}
    (hΔ : ∀ i j, Δ i j = Δ j i) (p : Fin N → ℝ) :
    ∑ i : Fin N, overallPhaseShift m Δ p i = 0 := by
  simp only [overallPhaseShift_def]
  set sgn : Fin N → Fin N → ℝ := fun i j ↦
    if p i ^ (m - 1) > p j ^ (m - 1) then (1 : ℝ)
      else if p i ^ (m - 1) < p j ^ (m - 1) then -1 else 0
  have hanti : ∀ i j, sgn i j = -sgn j i := fun i j ↦ by
    dsimp [sgn]
    rcases lt_trichotomy (p i ^ (m - 1)) (p j ^ (m - 1)) with hlt | heq | hgt
    · simp [hlt, not_lt_of_gt hlt]
    · simp [heq]
    · simp [hgt, not_lt_of_gt hgt]
  set S : ℝ := ∑ i : Fin N, ∑ j : Fin N, sgn i j * Δ i j
  have hswap : S = -S := by
    calc S = ∑ j : Fin N, ∑ i : Fin N, sgn i j * Δ i j := Finset.sum_comm
      _ = ∑ j : Fin N, ∑ i : Fin N, (-sgn j i) * Δ j i :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
            rw [hanti i j, hΔ i j]
      _ = -S := by simp only [neg_mul, Finset.sum_neg_distrib, S]
  change S = 0; linarith

/-- Zero total phase shift for the $N$-particle Calogero–Moser system under any $H = Q_m$ flow. -/
theorem sum_overallPhaseShift_cm_eq_zero {N : ℕ} (m : ℕ) (g : ℝ) (p : Fin N → ℝ) :
    ∑ i : Fin N, overallPhaseShift m (fun i j ↦ twoParticleShiftCM g (p i) (p j)) p i = 0 :=
  sum_overallPhaseShift_eq_zero m (fun i j ↦ twoParticleShiftCM_symm g (p i) (p j)) p

/-- All individual overall phase shifts vanish in the rational Calogero system (`Δ^C = 0`). -/
theorem overallPhaseShift_calogero_eq_zero {N : ℕ} (m : ℕ) (p : Fin N → ℝ) (i : Fin N) :
    overallPhaseShift m (fun _ _ ↦ twoParticleShiftC) p i = 0 := by
  simp [overallPhaseShift_def, twoParticleShiftC_def]

/-- Two-particle overall Calogero–Moser shift matches `twoParticleShiftCM`
(`Calogero.tex:244, 246`). -/
theorem overallPhaseShift_two_cm {m : ℕ} {g : ℝ} {p : Fin 2 → ℝ}
    (hvel : p 1 ^ (m - 1) < p 0 ^ (m - 1)) :
    overallPhaseShift m (fun i j ↦ twoParticleShiftCM g (p i) (p j)) p 0 =
        twoParticleShiftCM g (p 0) (p 1) ∧
      overallPhaseShift m (fun i j ↦ twoParticleShiftCM g (p i) (p j)) p 1 =
        -twoParticleShiftCM g (p 0) (p 1) := by
  have hgt : ¬ p 0 ^ (m - 1) < p 1 ^ (m - 1) := not_lt_of_gt hvel
  simp [overallPhaseShift_def, Fin.sum_univ_two, hvel, hgt,
    twoParticleShiftCM_symm g (p 1) (p 0)]

/-- Distinction between standard (`m = 2`) and higher-charge (`m = 3`) ordering
(`Calogero.tex:173`): when `p₀ < p₁ < 0`, `p₀ < p₁` orders negatively in `Q₂`, whereas `p₁² < p₀²`
reverses the sign in `Q₃`. -/
theorem overallPhaseShift_q2_vs_q3_reversal {p₀ p₁ : ℝ} (hlt : p₀ < p₁) (hneg : p₁ < 0) :
    (if p₀ ^ (2 - 1) > p₁ ^ (2 - 1) then (1 : ℝ)
      else if p₀ ^ (2 - 1) < p₁ ^ (2 - 1) then -1 else 0) = -1 ∧
    (if p₀ ^ (3 - 1) > p₁ ^ (3 - 1) then (1 : ℝ)
      else if p₀ ^ (3 - 1) < p₁ ^ (3 - 1) then -1 else 0) = 1 := by
  have hsq : p₁ ^ 2 < p₀ ^ 2 := by nlinarith
  simp [hlt, not_lt_of_gt hlt, hsq]

end Papers.arxiv_2307_15210
