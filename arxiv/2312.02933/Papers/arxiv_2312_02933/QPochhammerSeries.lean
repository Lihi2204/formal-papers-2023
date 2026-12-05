module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, George E. Andrews, Ken
   Ono, Ajit Singh, "Hook lengths in self-conjugate partitions", arXiv:2312.02933,
   https://arxiv.org/abs/2312.02933, DOI: https://doi.org/10.1090/bproc/220. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.RamanujanTheta

/-!
# Topology-Free Formal Infinite $q$-Pochhammer Symbol

This module defines the formal infinite $q$-Pochhammer symbol
$$
  (a; q)_\infty = \prod_{k = 0}^\infty (1 - a q^k)
$$
over an arbitrary commutative ring `R` via finite product cutoffs (`qPochInf`), eliminating any
topological hypothesis on `R`, and connects it to `HasProd` and `tprod` in
`PowerSeries.WithPiTopology` as well as `PowerSeries.pentagonalSeries`.

## Main declarations

- `Papers.arxiv_2312_02933.qPochInf`, `Papers.arxiv_2312_02933.qPochInf_def`: formal infinite
  $q$-Pochhammer symbol in `R⟦X⟧`.
- `Papers.arxiv_2312_02933.coeff_qPochInf_eq_coeff_prod_range`,
  `Papers.arxiv_2312_02933.hasProd_qPochInf`, `Papers.arxiv_2312_02933.qPochInf_eq_tprod`:
  finite-cutoff stabilization and infinite-product convergence in `PowerSeries.WithPiTopology`.
- `Papers.arxiv_2312_02933.constantCoeff_qPochInf`, `Papers.arxiv_2312_02933.isUnit_qPochInf`,
  `Papers.arxiv_2312_02933.qPochInf_zero_left`, `Papers.arxiv_2312_02933.qPochInf_succ_shift`,
  `Papers.arxiv_2312_02933.qPochInf_eq_qPochhammer_mul`,
  `Papers.arxiv_2312_02933.qPochInf_mul_even_odd`, `Papers.arxiv_2312_02933.map_qPochInf`,
  `Papers.arxiv_2312_02933.expand_qPochInf`: algebraic shift, finite-prefix factorization,
  even/odd splitting, ring-homomorphism functoriality, and power-series dilation laws.
- `Papers.arxiv_2312_02933.hasProd_qPochInf_neg_X_sq`,
  `Papers.arxiv_2312_02933.qPochInf_neg_X_sq_eq_tprod`,
  `Papers.arxiv_2312_02933.qPochInf_X_X_eq_pentagonalSeries`: specializations to
  $(-q; q^2)_\infty$ and Euler's pentagonal series $(q; q)_\infty$.

## Source correspondence

Source file: `Self-ConjugatePartitions_revision.tex` (Section 1, Eq.
(1.3), `arXiv:2312.02933`):

- Infinite $q$-Pochhammer symbol $(a; q)_\infty$: `qPochInf` and its algebraic and topological API.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_02933

open PowerSeries QAnalogue
open scoped PowerSeries.WithPiTopology

section QPochInf

variable {R : Type*} [CommRing R]

private lemma coeff_eq_of_X_pow_dvd_sub {f g : R⟦X⟧} {n : ℕ} (h : X ^ (n + 1) ∣ f - g) :
    coeff n f = coeff n g := by
  have h0 : coeff n (f - g) = 0 := X_pow_dvd_iff.mp h n (Nat.lt_succ_self n)
  rwa [map_sub, sub_eq_zero] at h0

private lemma X_pow_dvd_sub_of_coeff_eq {f g : R⟦X⟧} {d : ℕ}
    (h : ∀ e ≤ d, coeff e f = coeff e g) : X ^ (d + 1) ∣ f - g := by
  rw [X_pow_dvd_iff]; intro e he; rw [map_sub, sub_eq_zero]; exact h e (Nat.lt_succ_iff.mp he)

/-- The formal infinite $q$-Pochhammer symbol $(a; q)_\infty = \prod_{k = 0}^\infty (1 - a q^k)$
in `R⟦X⟧`, defined purely algebraically via finite cutoffs so that no topology on `R` is
required. -/
noncomputable def qPochInf (a q : R⟦X⟧) : R⟦X⟧ :=
  mk fun n ↦ coeff n (∏ k ∈ Finset.range (n + 1), (1 - a * q ^ k))

/-- Definitional formula for `qPochInf`. -/
lemma qPochInf_def (a q : R⟦X⟧) :
    qPochInf a q = mk fun n ↦ coeff n (∏ k ∈ Finset.range (n + 1), (1 - a * q ^ k)) := rfl

/-- When `constantCoeff q = 0`, the `n`-th coefficient of `qPochInf a q` stabilizes at any finite
product cutoff `N > n`. -/
theorem coeff_qPochInf_eq_coeff_prod_range (a : R⟦X⟧) {q : R⟦X⟧} (hq : constantCoeff q = 0)
    {n N : ℕ} (hN : n < N) :
    coeff n (qPochInf a q) = coeff n (∏ k ∈ Finset.range N, (1 - a * q ^ k)) := by
  rw [qPochInf_def, coeff_mk]
  refine (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
    (Finset.range_mono (Nat.succ_le_of_lt hN)) fun k hk ↦ ?_).symm
  rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hk; rw [sub_sub_cancel_left]
  exact dvd_neg.mpr (dvd_mul_of_dvd_right
    ((pow_dvd_pow (X : R⟦X⟧) (by omega : n + 1 ≤ k)).trans
      (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hq) k)) a)

private lemma X_pow_dvd_qPochInf_sub_prod_range (a : R⟦X⟧) {q : R⟦X⟧} (hq : constantCoeff q = 0)
    {d N : ℕ} (hN : d < N) :
    X ^ (d + 1) ∣ qPochInf a q - ∏ k ∈ Finset.range N, (1 - a * q ^ k) :=
  X_pow_dvd_sub_of_coeff_eq fun _ he ↦
    coeff_qPochInf_eq_coeff_prod_range a hq (lt_of_le_of_lt he hN)

/-- Coefficientwise convergence of the infinite product `k ↦ 1 - a * q ^ k` to `qPochInf a q`
whenever `constantCoeff q = 0`. -/
theorem hasProd_qPochInf [TopologicalSpace R] (a : R⟦X⟧) {q : R⟦X⟧} (hq : constantCoeff q = 0) :
    HasProd (fun k : ℕ ↦ 1 - a * q ^ k) (qPochInf a q) :=
  hasProd_one_sub_mul_pow a hq

/-- Over a Hausdorff ring `R`, `qPochInf a q` equals the `tprod` `∏' k : ℕ, (1 - a * q ^ k)`
whenever `constantCoeff q = 0`. -/
theorem qPochInf_eq_tprod [TopologicalSpace R] [T2Space R] (a : R⟦X⟧) {q : R⟦X⟧}
    (hq : constantCoeff q = 0) :
    qPochInf a q = ∏' k : ℕ, (1 - a * q ^ k) :=
  (hasProd_qPochInf a hq).tprod_eq.symm

@[simp, grind =] lemma constantCoeff_qPochInf (a q : R⟦X⟧) :
    constantCoeff (qPochInf a q) = 1 - constantCoeff a := by
  rw [← coeff_zero_eq_constantCoeff_apply, qPochInf_def, coeff_mk]; simp

/-- If `constantCoeff a = 0`, then `qPochInf a q` is a unit in `R⟦X⟧`. -/
theorem isUnit_qPochInf {a q : R⟦X⟧} (ha : constantCoeff a = 0) : IsUnit (qPochInf a q) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_qPochInf, ha, sub_zero]; exact isUnit_one

@[simp, grind =] lemma qPochInf_zero_left (q : R⟦X⟧) : qPochInf (0 : R⟦X⟧) q = 1 := by
  ext n; rw [qPochInf_def, coeff_mk]; simp

/-- One-step shift identity `(a; q)_\infty = (1 - a) (a q; q)_\infty` whenever
`constantCoeff q = 0`. -/
theorem qPochInf_succ_shift (a : R⟦X⟧) {q : R⟦X⟧} (hq : constantCoeff q = 0) :
    qPochInf a q = (1 - a) * qPochInf (a * q) q := by
  ext n
  have hd : X ^ (n + 1) ∣ (1 - a) * qPochInf (a * q) q -
      (1 - a) * ∏ k ∈ Finset.range (n + 1), (1 - a * q * q ^ k) := by
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (X_pow_dvd_qPochInf_sub_prod_range (a * q) hq (Nat.lt_succ_self n)) _
  rw [coeff_eq_of_X_pow_dvd_sub hd, coeff_qPochInf_eq_coeff_prod_range a hq (by omega : n < n + 2)]
  congr 1; simpa only [qPochhammer_def] using qPochhammer_succ_left a q (n + 1)

/-- Finite-prefix factorization `(a; q)_\infty = (a; q)_m (a q^m; q)_\infty` whenever
`constantCoeff q = 0`. -/
theorem qPochInf_eq_qPochhammer_mul (a : R⟦X⟧) {q : R⟦X⟧} (hq : constantCoeff q = 0) (m : ℕ) :
    qPochInf a q = qPochhammer a q m * qPochInf (a * q ^ m) q := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ih, qPochInf_succ_shift (a * q ^ m) hq, qPochhammer_succ_right, mul_assoc, mul_assoc,
      ← pow_succ]

/-- Even/odd product splitting `(a; q^2)_\infty (a q; q^2)_\infty = (a; q)_\infty` whenever
`constantCoeff q = 0`. -/
theorem qPochInf_mul_even_odd (a : R⟦X⟧) {q : R⟦X⟧} (hq : constantCoeff q = 0) :
    qPochInf a (q ^ 2) * qPochInf (a * q) (q ^ 2) = qPochInf a q := by
  have hq2 : constantCoeff (q ^ 2) = 0 := by simp [hq]
  ext n; set N := n + 1
  have h1 := X_pow_dvd_qPochInf_sub_prod_range a hq2 (Nat.lt_succ_self n)
  have h2 := X_pow_dvd_qPochInf_sub_prod_range (a * q) hq2 (Nat.lt_succ_self n)
  have hmul : X ^ (n + 1) ∣ qPochInf a (q ^ 2) * qPochInf (a * q) (q ^ 2) -
      (∏ k ∈ Finset.range N, (1 - a * (q ^ 2) ^ k)) *
        (∏ k ∈ Finset.range N, (1 - a * q * (q ^ 2) ^ k)) := by
    set A := ∏ k ∈ Finset.range N, (1 - a * (q ^ 2) ^ k)
    set B := ∏ k ∈ Finset.range N, (1 - a * q * (q ^ 2) ^ k)
    rw [show qPochInf a (q ^ 2) * qPochInf (a * q) (q ^ 2) - A * B =
      (qPochInf a (q ^ 2) - A) * qPochInf (a * q) (q ^ 2) + A * (qPochInf (a * q) (q ^ 2) - B) by
      ring]
    exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)
  rw [coeff_eq_of_X_pow_dvd_sub hmul,
    coeff_qPochInf_eq_coeff_prod_range a hq (by omega : n < 2 * N)]
  congr 1; rw [← Finset.prod_mul_distrib]; clear h1 h2 hmul
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
      Finset.prod_range_succ, Finset.prod_range_succ, ← pow_mul, mul_assoc a q, ← pow_succ']
    ring

/-- Every ring homomorphism `φ : R →+* S` unconditionally commutes with `qPochInf`. -/
theorem map_qPochInf {S : Type*} [CommRing S] (φ : R →+* S) (a q : R⟦X⟧) :
    map φ (qPochInf a q) = qPochInf (map φ a) (map φ q) := by
  ext n
  rw [coeff_map, qPochInf_def, coeff_mk, qPochInf_def, coeff_mk, ← coeff_map, map_prod]
  congr 1; exact Finset.prod_congr rfl fun k _ ↦ by simp

/-- Power-series dilation commutes with `qPochInf` whenever `m ≠ 0` and
`constantCoeff q = 0`. -/
theorem expand_qPochInf {m : ℕ} (hm : m ≠ 0) (a : R⟦X⟧) {q : R⟦X⟧} (hq : constantCoeff q = 0) :
    expand m hm (qPochInf a q) = qPochInf (expand m hm a) (expand m hm q) := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  have hqm : constantCoeff (expand m hm q) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, ← Nat.mul_zero m, coeff_expand_mul,
      coeff_zero_eq_constantCoeff_apply, hq]
  rw [qPochInf_eq_tprod a hq, qPochInf_eq_tprod _ hqm,
    expand_tprod (hasProd_qPochInf a hq).multipliable m hm]
  congr 1; funext k; simp

/-- Infinite product convergence `HasProd (fun k ↦ 1 + X ^ (2 * k + 1)) (qPochInf (-X) (X ^ 2))`. -/
theorem hasProd_qPochInf_neg_X_sq [TopologicalSpace R] :
    HasProd (fun k : ℕ ↦ 1 + (X : R⟦X⟧) ^ (2 * k + 1)) (qPochInf (-X) (X ^ 2)) :=
  (hasProd_qPochInf (-X : R⟦X⟧) (q := X ^ 2) (by simp)).congr_fun fun k ↦ by
    rw [neg_mul, sub_neg_eq_add, ← pow_mul, ← pow_succ']

/-- Over a Hausdorff ring `R`, `qPochInf (-X) (X ^ 2) = ∏' k, (1 + X ^ (2 * k + 1))`. -/
theorem qPochInf_neg_X_sq_eq_tprod [TopologicalSpace R] [T2Space R] :
    qPochInf (-X : R⟦X⟧) (X ^ 2) = ∏' k : ℕ, (1 + (X : R⟦X⟧) ^ (2 * k + 1)) :=
  (hasProd_qPochInf_neg_X_sq (R := R)).tprod_eq.symm

/-- Identification `(X; X)_\infty = \mathrm{pentagonalSeries}\,R` over any commutative ring `R`. -/
theorem qPochInf_X_X_eq_pentagonalSeries : qPochInf (X : R⟦X⟧) X = pentagonalSeries R := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  rw [qPochInf_eq_tprod (X : R⟦X⟧) constantCoeff_X, ← WithPiTopology.tprod_one_sub_X_pow R]
  congr 1; funext k; rw [← pow_succ']

end QPochInf

end Papers.arxiv_2312_02933

end
