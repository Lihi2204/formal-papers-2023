

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sho Kubota, Hiroto Sekido, Kiyoto Yoshino,
   "Regular graphs to induce even periodic Grover walks", arXiv:2307.13227,
   https://arxiv.org/abs/2307.13227. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.GroverSpectrum

import PaperLib.Combinatorics.SimpleGraph.GallaiTree
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Preliminaries for Even-Periodic Regular Grover Walks (arXiv:2307.13227)

Formalizes the Section 2 preliminary graph, spectral, and periodicity results for Kubota, Sekido,
and Yoshino's classification of even-periodic regular graphs (*Regular graphs to induce even
periodic Grover walks*, arXiv:2307.13227, `main.tex`):

1. **Cyclotomic cosine complement symmetry and Galois orbits (`Complex`)**:
   `Complex.cyclotomicCos_sub_left_two_mul`, `Complex.cyclotomicCos_two_mul_sub_nat`
   ($\cos(2\pi (l - j) / (2l)) = -\cos(2\pi j / (2l))$), and
   `Complex.exists_cyclotomicCos_of_mem_cyclotomicGalOrbit_cos_dvd`.
2. **Trace, eigenvalue power sums, and SMT/Handshaking boundary-case counterexamples**:
   `SimpleGraph.sum_roots_charpoly_symNormAdjMatrix_eq_zero` ($\sum \lambda_T = \tr T = 0$),
   `SimpleGraph.sum_sq_roots_charpoly_symNormAdjMatrix_eq_trace_sq`,
   `SimpleGraph.sum_sq_roots_charpoly_symNormAdjMatrix_of_regular`,
   `SimpleGraph.mul_trace_symNormAdjMatrix_sq_of_regular` ($k \tr(T^2) = |V|$),
   `SimpleGraph.not_mul_trace_symNormAdjMatrix_sq_bot_fin_one`, and
   `SimpleGraph.not_smt_bot_fin_one`.
3. **Cycle graph periodicity**:
   `SimpleGraph.isGroverPeriodicWith_cycleGraph_two`,
   `SimpleGraph.isGroverPeriodicWith_cycleGraph_of_pos`,
   `SimpleGraph.isGroverPeriodicWith_cycleGraph_two_mul`, and
   `SimpleGraph.not_isGroverPeriodicWith_cycleGraph_zero`.
4. **Small-graph, degree-0, and degree-1 classifications**:
   `SimpleGraph.Connected.card_eq_one_of_isRegularOfDegree_zero`,
   `SimpleGraph.isGroverPeriodicWith_one_of_card_eq_one`,
   `SimpleGraph.Connected.nonempty_iso_cycleGraph_two_of_card_eq_two`,
   `SimpleGraph.Connected.isRegularOfDegree_one_of_card_eq_two`,
   `SimpleGraph.Connected.isGroverPeriodicWith_two_of_card_eq_two`,
   `SimpleGraph.Connected.card_eq_two_of_isRegularOfDegree_one`,
   `SimpleGraph.Connected.nonempty_iso_cycleGraph_two_of_isRegularOfDegree_one`,
   `SimpleGraph.Connected.isGroverPeriodicWith_two_of_isRegularOfDegree_one`,
   `SimpleGraph.Connected.two_le_card_of_isGroverPeriodicWith_of_ne_one`,
   `SimpleGraph.Connected.two_le_card_of_isGroverPeriodicWith_two_mul`,
   `SimpleGraph.two_le_card_of_isRegularOfDegree_pos`,
   `SimpleGraph.Connected.one_le_degree_of_two_le_card_of_isRegularOfDegree`, and
   `SimpleGraph.Connected.two_le_degree_of_isGroverPeriodicWith_of_two_lt`.
5. **Cosine spectrum multiplicity decomposition**:
   `SimpleGraph.Connected.roots_charpoly_symNormAdjMatrix_of_isGroverPeriodicWith`,
   `SimpleGraph.Connected.count_cyclotomicCos_zero_of_isGroverPeriodicWith`,
   `SimpleGraph.Connected.count_cyclotomicCos_half_le_one`,
   `SimpleGraph.Connected.count_cyclotomicCos_half_of_isGroverPeriodicWith`,
   `SimpleGraph.Connected.isBipartite_iff_count_cyclotomicCos_half_of_isGroverPeriodicWith`,
   `SimpleGraph.Connected.sum_count_cyclotomicCos_eq_card`,
   `SimpleGraph.Connected.sum_map_roots_charpoly_symNormAdjMatrix_eq_of_pow_eq_one`,
   `SimpleGraph.Connected.sum_count_cyclotomicCos_mul_eq_zero`,
   `SimpleGraph.Connected.sum_count_cyclotomicCos_mul_sq_of_regular`, and
   `SimpleGraph.Connected.exists_cosine_spectrum_of_isGroverPeriodicWith`.
6. **Galois-orbit multiplicity invariance and bipartite spectral symmetry**:
   `SimpleGraph.count_roots_symNormAdjMatrix_eq_of_mem_cyclotomicGalOrbit`,
   `SimpleGraph.IsBipartite.charpoly_neg_symNormAdjMatrix`,
   `SimpleGraph.IsBipartite.count_roots_charpoly_symNormAdjMatrix_neg`, and
   `SimpleGraph.IsBipartite.count_roots_symNormAdjMatrix_cyclotomicCos_sub`.
7. **Connected 2-regular cycle bridge**:
   `SimpleGraph.Connected.isGroverPeriodicWith_of_isRegularOfDegree_two` and
   `SimpleGraph.Connected.nonempty_iso_cycleGraph_of_two_regular_of_isGroverPeriodicWith`.

## Main declarations

- `Complex.cyclotomicCos_sub_left_two_mul`, `Complex.cyclotomicCos_two_mul_sub_nat`,
  `Complex.exists_cyclotomicCos_of_mem_cyclotomicGalOrbit_cos_dvd`
- `SimpleGraph.sum_roots_charpoly_symNormAdjMatrix_eq_zero`,
  `SimpleGraph.sum_sq_roots_charpoly_symNormAdjMatrix_eq_trace_sq`,
  `SimpleGraph.sum_sq_roots_charpoly_symNormAdjMatrix_of_regular`,
  `SimpleGraph.mul_trace_symNormAdjMatrix_sq_of_regular`,
  `SimpleGraph.not_mul_trace_symNormAdjMatrix_sq_bot_fin_one`,
  `SimpleGraph.not_smt_bot_fin_one`
- `SimpleGraph.isGroverPeriodicWith_cycleGraph_two`,
  `SimpleGraph.isGroverPeriodicWith_cycleGraph_of_pos`,
  `SimpleGraph.isGroverPeriodicWith_cycleGraph_two_mul`,
  `SimpleGraph.not_isGroverPeriodicWith_cycleGraph_zero`
- `SimpleGraph.Connected.card_eq_one_of_isRegularOfDegree_zero`,
  `SimpleGraph.isGroverPeriodicWith_one_of_card_eq_one`,
  `SimpleGraph.Connected.nonempty_iso_cycleGraph_two_of_card_eq_two`,
  `SimpleGraph.Connected.isRegularOfDegree_one_of_card_eq_two`,
  `SimpleGraph.Connected.isGroverPeriodicWith_two_of_card_eq_two`,
  `SimpleGraph.Connected.card_eq_two_of_isRegularOfDegree_one`,
  `SimpleGraph.Connected.nonempty_iso_cycleGraph_two_of_isRegularOfDegree_one`,
  `SimpleGraph.Connected.isGroverPeriodicWith_two_of_isRegularOfDegree_one`,
  `SimpleGraph.Connected.two_le_card_of_isGroverPeriodicWith_of_ne_one`,
  `SimpleGraph.Connected.two_le_card_of_isGroverPeriodicWith_two_mul`,
  `SimpleGraph.two_le_card_of_isRegularOfDegree_pos`,
  `SimpleGraph.Connected.one_le_degree_of_two_le_card_of_isRegularOfDegree`,
  `SimpleGraph.Connected.two_le_degree_of_isGroverPeriodicWith_of_two_lt`
- `SimpleGraph.Connected.roots_charpoly_symNormAdjMatrix_of_isGroverPeriodicWith`,
  `SimpleGraph.Connected.count_cyclotomicCos_zero_of_isGroverPeriodicWith`,
  `SimpleGraph.Connected.count_cyclotomicCos_half_le_one`,
  `SimpleGraph.Connected.count_cyclotomicCos_half_of_isGroverPeriodicWith`,
  `SimpleGraph.Connected.isBipartite_iff_count_cyclotomicCos_half_of_isGroverPeriodicWith`,
  `SimpleGraph.Connected.sum_count_cyclotomicCos_eq_card`,
  `SimpleGraph.Connected.sum_map_roots_charpoly_symNormAdjMatrix_eq_of_pow_eq_one`,
  `SimpleGraph.Connected.sum_count_cyclotomicCos_mul_eq_zero`,
  `SimpleGraph.Connected.sum_count_cyclotomicCos_mul_sq_of_regular`,
  `SimpleGraph.Connected.exists_cosine_spectrum_of_isGroverPeriodicWith`
- `SimpleGraph.count_roots_symNormAdjMatrix_eq_of_mem_cyclotomicGalOrbit`,
  `SimpleGraph.IsBipartite.charpoly_neg_symNormAdjMatrix`,
  `SimpleGraph.IsBipartite.count_roots_charpoly_symNormAdjMatrix_neg`,
  `SimpleGraph.IsBipartite.count_roots_symNormAdjMatrix_cyclotomicCos_sub`
- `SimpleGraph.Connected.isGroverPeriodicWith_of_isRegularOfDegree_two`,
  `SimpleGraph.Connected.nonempty_iso_cycleGraph_of_two_regular_of_isGroverPeriodicWith`

## Source correspondence

Corresponds to Section 2 (`Preliminaries`) of `main.tex`:
- Equation (1): `SimpleGraph.sum_roots_charpoly_symNormAdjMatrix_eq_zero`.
- Theorem 2.1: `SimpleGraph.isGroverPeriodic_iff_exists_forall_roots_pow_eq_one` (from
  `GroverWalk`).
- Theorem 2.2 (`main.tex` lines 234–243): `SimpleGraph.Connected.roots_charpoly_groverMatrix`
  (repaired with `2 ≤ Fintype.card V`; disproved at `|V| = 1` on $K_1$ by
  `SimpleGraph.not_smt_bot_fin_one`).
- Lemma 2.3:
  `SimpleGraph.Connected.exists_cosine_spectrum_of_isGroverPeriodicWith` and the `count` /
  moment APIs around `Complex.cyclotomicCos (2 * l) j`.
- Lemma 2.5 (Equation (2)):
  `SimpleGraph.sum_sq_roots_charpoly_symNormAdjMatrix_of_regular`,
  `SimpleGraph.mul_trace_symNormAdjMatrix_sq_of_regular` (repaired with `0 < k`; disproved at
  $k = 0$ on $K_1$ by `SimpleGraph.not_mul_trace_symNormAdjMatrix_sq_bot_fin_one`), and
  `SimpleGraph.Connected.sum_count_cyclotomicCos_mul_sq_of_regular`.
- Lemma 2.6: `SimpleGraph.isGroverPeriodicWith_cycleGraph_of_pos`,
  `SimpleGraph.isGroverPeriodicWith_cycleGraph_two_mul`,
  `SimpleGraph.not_isGroverPeriodicWith_cycleGraph_zero`, and
  `SimpleGraph.Connected.isGroverPeriodicWith_of_isRegularOfDegree_two`.

## Formalization notes

See `README.md#formalization-notes` for full details on:
1. Theorem 2.2 (unlabeled Spectral Mapping Theorem, `main.tex` lines 234–243): omits `2 ≤ |V|`,
   refuted on `K₁ = (⊥ : SimpleGraph (Fin 1))` by `SimpleGraph.not_smt_bot_fin_one`.
2. Lemma 2.5 (`main.tex` lines 286–292): omits `0 < k`, refuted at `k = 0` on `K₁` by
   `SimpleGraph.not_mul_trace_symNormAdjMatrix_sq_bot_fin_one`.
-/

@[expose] public section

open Finset Matrix Polynomial

namespace Papers.arxiv_2307_13227

namespace Complex

open _root_.Complex

section CyclotomicCosineHelpers

private lemma cyclotomicCos_eq_of_two_mul_le (n : ℕ) (hn : n ≠ 0) (m : ℤ) :
    ∃ k : ℕ, 2 * k ≤ n ∧ cyclotomicCos n m = cyclotomicCos n k := by
  have hn_pos : 0 < (n : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hn)
  let r : ℕ := (m % (n : ℤ)).toNat
  have hr_nn : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m hn_pos.ne'
  have hr_cast : (r : ℤ) = m % (n : ℤ) := Int.toNat_of_nonneg hr_nn
  have hr_lt : r < n := Int.ofNat_lt.mp (hr_cast.symm ▸ Int.emod_lt_of_pos m hn_pos)
  have hmod : m = (r : ℤ) + (m / (n : ℤ)) * (n : ℤ) := by
    have hdiv := Int.mul_ediv_add_emod m (n : ℤ)
    linarith
  have hcos_r : cyclotomicCos n m = cyclotomicCos n r := by
    conv_lhs => rw [hmod]
    exact cyclotomicCos_add_mul n r (m / (n : ℤ))
  by_cases hle : 2 * r ≤ n
  · exact ⟨r, hle, hcos_r⟩
  · refine ⟨n - r, by omega, ?_⟩
    rw [hcos_r]
    have hr_le : r ≤ n := hr_lt.le
    have hsub : ((n - r : ℕ) : ℤ) = (-(r : ℤ)) + 1 * (n : ℤ) := by omega
    rw [hsub, cyclotomicCos_add_mul, cyclotomicCos_neg]

/-- Complement symmetry of cyclotomic cosines at even denominator `2 * l`: for `l ≠ 0` and
`j : ℤ`, `cyclotomicCos (2 * l) (l - j) = -cyclotomicCos (2 * l) j`. -/
theorem cyclotomicCos_sub_left_two_mul {l : ℕ} (hl : l ≠ 0) (j : ℤ) :
    cyclotomicCos (2 * l) ((l : ℤ) - j) = -cyclotomicCos (2 * l) j := by
  rw [cyclotomicCos_def, cyclotomicCos_def]
  have hlR : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl
  have harg : 2 * Real.pi * (((l : ℤ) - j : ℤ) : ℝ) / ↑(2 * l) =
      Real.pi - 2 * Real.pi * (j : ℝ) / ↑(2 * l) := by
    push_cast
    field_simp [hlR]
  rw [harg, Real.cos_pi_sub]

/-- Complement symmetry of cyclotomic cosines for natural indices `j ≤ l` (`l ≠ 0`):
`cyclotomicCos (2 * l) ↑(l - j) = -cyclotomicCos (2 * l) j`. -/
theorem cyclotomicCos_two_mul_sub_nat {l j : ℕ} (hl : l ≠ 0) (hj : j ≤ l) :
    cyclotomicCos (2 * l) ((l - j : ℕ) : ℤ) = -cyclotomicCos (2 * l) j := by
  have hcast : ((l - j : ℕ) : ℤ) = (l : ℤ) - (j : ℤ) := Nat.cast_sub hj
  rw [hcast, cyclotomicCos_sub_left_two_mul hl]

/-- Every element of the Galois orbit `cyclotomicGalOrbit n (cyclotomicCos n d : ℂ)` (`n ≠ 0`,
`d ∣ n`, `d ≠ 0`) is a real cyclotomic cosine `(cyclotomicCos n k : ℂ)` with `2 * k ≤ n`. -/
theorem exists_cyclotomicCos_of_mem_cyclotomicGalOrbit_cos_dvd {n d : ℕ} (hn : n ≠ 0)
    (hd : d ∣ n) (hd0 : d ≠ 0) {α : ℂ}
    (hα : α ∈ cyclotomicGalOrbit n (cyclotomicCos n d : ℂ)) :
    ∃ k : ℕ, 2 * k ≤ n ∧ α = (cyclotomicCos n k : ℂ) := by
  have hnm : n / d ≠ 0 := by
    intro h0
    rcases Nat.div_eq_zero_iff.mp h0 with h | h
    · exact hd0 h
    · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd).not_gt h
  rw [cyclotomicGalOrbit_cos_dvd hn hd hd0, ← image_cos_cyclotomicGalOrbit_zeta hnm,
    Finset.mem_image] at hα
  obtain ⟨z, hz, rfl⟩ := hα
  rw [cyclotomicGalOrbit_zeta_eq_image_coprime hnm, Finset.mem_image] at hz
  obtain ⟨a, _, rfl⟩ := hz
  have hcos_eq :
      (exp (2 * Real.pi * I / ↑(n / d)) ^ a +
          (exp (2 * Real.pi * I / ↑(n / d)) ^ a)⁻¹) / 2 =
        (cyclotomicCos (n / d) a : ℂ) := by
    simpa [_root_.zpow_neg, zpow_natCast] using (ofReal_cyclotomicCos hnm a).symm
  have hdiv : cyclotomicCos (n / d) a = cyclotomicCos n (d * a) := by
    obtain ⟨m, hm⟩ := hd
    have hm_eq : n / d = m := by rw [hm, Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hd0)]
    rw [hm_eq, cyclotomicCos_def, cyclotomicCos_def, hm]
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
    congr 1
    push_cast
    field_simp [hdR]
  obtain ⟨k, hk_le, hk_eq⟩ := cyclotomicCos_eq_of_two_mul_le n hn (d * a)
  exact ⟨k, hk_le, by rw [hcos_eq, hdiv, hk_eq]⟩

end CyclotomicCosineHelpers

end Complex

namespace SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Trace and Eigenvalue Power-Sum Identities for `symNormAdjMatrix` -/

section TraceAndSums

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The sum of all roots of `G.symNormAdjMatrix.charpoly` is `0`. -/
theorem sum_roots_charpoly_symNormAdjMatrix_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.symNormAdjMatrix.charpoly.roots.sum = 0 := by
  let hT := G.isHermitian_symNormAdjMatrix
  rw [hT.roots_charpoly_eq_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, Function.id_comp]
  have htr : ∑ v : V, hT.eigenvalues v = (G.symNormAdjMatrix ^ 1).trace := by
    simpa using (hT.trace_pow_eq_sum_eigenvalues_pow 1).symm
  rw [pow_one, G.trace_symNormAdjMatrix] at htr
  exact htr

/-- The sum of squares of the eigenvalues of `G.symNormAdjMatrix` equals `tr(T(G)^2)`. -/
theorem sum_sq_roots_charpoly_symNormAdjMatrix_eq_trace_sq (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (G.symNormAdjMatrix.charpoly.roots.map (· ^ 2)).sum = (G.symNormAdjMatrix ^ 2).trace := by
  let hT := G.isHermitian_symNormAdjMatrix
  rw [hT.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  simp only [Function.comp_def, RCLike.ofReal_real_eq_id, id_eq]
  exact (hT.trace_pow_eq_sum_eigenvalues_pow 2).symm

/-- Handshaking spectral square-sum identity: for any `k`-regular graph (`0 < k`), the sum of
squares of the eigenvalues of `G.symNormAdjMatrix` equals `|V| / k`. -/
theorem sum_sq_roots_charpoly_symNormAdjMatrix_of_regular (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hreg : G.IsRegularOfDegree k) (hk : 0 < k) :
    (G.symNormAdjMatrix.charpoly.roots.map (· ^ 2)).sum = (Fintype.card V : ℝ) / (k : ℝ) := by
  rw [sum_sq_roots_charpoly_symNormAdjMatrix_eq_trace_sq G,
    G.trace_symNormAdjMatrix_sq_of_regular hreg hk]

/-- Cross-multiplied handshaking trace formula: for any `k`-regular graph (`0 < k`),
`k * tr(T(G)^2) = |V|`. -/
theorem mul_trace_symNormAdjMatrix_sq_of_regular (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hreg : G.IsRegularOfDegree k) (hk : 0 < k) :
    (k : ℝ) * (G.symNormAdjMatrix ^ 2).trace = (Fintype.card V : ℝ) := by
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [G.trace_symNormAdjMatrix_sq_of_regular hreg hk, mul_div_cancel₀ _ hkR]

/-- Boundary-case counterexample for Lemma 2.5 (Equation (2)): on `K₁ = (⊥ : SimpleGraph (Fin 1))`
(which is connected and `0`-regular), the cross-multiplied handshaking identity `0 * tr(T^2) = |V|`
fails since `0 ≠ 1`. Thus `0 < k` is necessary. -/
theorem not_mul_trace_symNormAdjMatrix_sq_bot_fin_one :
    (⊥ : SimpleGraph (Fin 1)).Connected ∧
      (⊥ : SimpleGraph (Fin 1)).IsRegularOfDegree 0 ∧
      (0 : ℝ) * ((⊥ : SimpleGraph (Fin 1)).symNormAdjMatrix ^ 2).trace ≠
        (Fintype.card (Fin 1) : ℝ) := by
  refine ⟨Connected.mk fun u v ↦ Subsingleton.elim u v ▸ Reachable.refl u,
    fun v ↦ by simp, ?_⟩
  simp

/-- Boundary-case counterexample for Theorem 2.2 (`main.tex` lines 234–243):
`K₁ = (⊥ : SimpleGraph (Fin 1))` is connected, yet `Spec(U(K₁)) = ∅` while
`Spec(T(K₁)).bind groverOrbitMultiset = {i, -i} ≠ ∅` and `|E| - |V| + dim ker(T + I) = -1 < 0`.
Thus `2 ≤ |V|` is necessary. -/
theorem not_smt_bot_fin_one :
    (⊥ : SimpleGraph (Fin 1)).Connected ∧
      (⊥ : SimpleGraph (Fin 1)).groverMatrix.charpoly.roots = 0 ∧
      (⊥ : SimpleGraph (Fin 1)).symNormAdjMatrix.charpoly.roots.bind groverOrbitMultiset ≠ 0 ∧
      ((⊥ : SimpleGraph (Fin 1)).edgeFinset.card : ℤ) - (Fintype.card (Fin 1) : ℤ) +
        (Module.finrank ℝ
          (LinearMap.ker (Matrix.toEuclideanLin (⊥ : SimpleGraph (Fin 1)).symNormAdjMatrix +
            LinearMap.id)) : ℤ) = -1 :=
  ⟨Connected.mk fun u v ↦ Subsingleton.elim u v ▸ Reachable.refl u,
    not_roots_charpoly_groverMatrix_bot_fin_one⟩

end TraceAndSums

/-! ### 2. Cycle Graph Periodicity Helpers -/

section CyclePeriodicity

/-- Concrete witness: `cycleGraph 2` (`K₂`) has minimal Grover period `2`. -/
theorem isGroverPeriodicWith_cycleGraph_two : (cycleGraph 2).IsGroverPeriodicWith 2 := by
  let e : cycleGraph 2 ≃g (⊤ : SimpleGraph (Fin 2)) :=
    { toEquiv := Equiv.refl (Fin 2)
      map_rel_iff' := fun {a b} ↦ by simp [cycleGraph_two_eq_top] }
  exact (e.isGroverPeriodicWith_iff 2).mpr isGroverPeriodicWith_top_fin_two

/-- Every nonempty cycle graph `cycleGraph n` (`1 ≤ n`) has minimal Grover period `n`. -/
theorem isGroverPeriodicWith_cycleGraph_of_pos {n : ℕ} (hn : 1 ≤ n) :
    (cycleGraph n).IsGroverPeriodicWith n := by
  rcases Nat.lt_trichotomy n 2 with hlt | rfl | hgt
  · have hn1 : n = 1 := by omega
    subst hn1
    let e : cycleGraph 1 ≃g (⊥ : SimpleGraph (Fin 1)) :=
      { toEquiv := Equiv.refl (Fin 1)
        map_rel_iff' := fun {a b} ↦ by simp [cycleGraph_one_eq_bot] }
    exact (e.isGroverPeriodicWith_iff 1).mpr isGroverPeriodicWith_bot_fin_one
  · exact isGroverPeriodicWith_cycleGraph_two
  · exact isGroverPeriodicWith_cycleGraph hgt

/-- Every even cycle graph `cycleGraph (2 * l)` (`1 ≤ l`) has minimal Grover period `2 * l`. -/
theorem isGroverPeriodicWith_cycleGraph_two_mul {l : ℕ} (hl : 1 ≤ l) :
    (cycleGraph (2 * l)).IsGroverPeriodicWith (2 * l) :=
  isGroverPeriodicWith_cycleGraph_of_pos (by omega)

/-- Sharpness witness for `1 ≤ n`: `cycleGraph 0` is not `0`-periodic. -/
theorem not_isGroverPeriodicWith_cycleGraph_zero :
    ¬ (cycleGraph 0).IsGroverPeriodicWith 0 :=
  fun h ↦ absurd h.pos (Nat.lt_irrefl 0)

end CyclePeriodicity

/-! ### 3. Small-Graph, Degree-0, and Degree-1 Classifications -/

section SmallGraphClassification

/-- A connected `0`-regular finite graph has `1` vertex. -/
theorem Connected.card_eq_one_of_isRegularOfDegree_zero {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree 0) : Fintype.card V = 1 := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
  by_contra hne
  have h2 : 2 ≤ Fintype.card V := by omega
  obtain ⟨v₀⟩ := hconn.nonempty
  have hdeg := hconn.degree_pos_of_two_le_card h2 v₀
  rw [hreg.degree_eq v₀] at hdeg
  omega

/-- Every `1`-vertex graph has minimal Grover period `1`. -/
theorem isGroverPeriodicWith_one_of_card_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : Fintype.card V = 1) :
    G.IsGroverPeriodicWith 1 := by
  have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  let iso : G ≃g (⊥ : SimpleGraph (Fin 1)) :=
    { toEquiv := Fintype.equivFinOfCardEq hcard
      map_rel_iff' := fun {a b} ↦ by simp [Subsingleton.elim a b] }
  exact (iso.isGroverPeriodicWith_iff 1).mpr isGroverPeriodicWith_bot_fin_one

private lemma connected_eq_top_of_card_eq_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : Fintype.card V = 2) : G = ⊤ := by
  classical
  ext u v
  simp only [top_adj]
  refine ⟨fun hadj ↦ hadj.ne, fun huv ↦ ?_⟩
  obtain ⟨p⟩ := hconn u v
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ w _ hadj _ =>
    have hw_ne : w ≠ u := hadj.ne.symm
    have hpair : ({u, w} : Finset V) = Finset.univ :=
      Finset.eq_univ_of_card {u, w} (by rw [Finset.card_pair hw_ne.symm, hcard])
    have hv_mem : v ∈ ({u, w} : Finset V) := hpair ▸ Finset.mem_univ v
    rcases Finset.mem_insert.mp hv_mem with rfl | hwv
    · exact absurd rfl huv
    · rw [Finset.mem_singleton.mp hwv]
      exact hadj

/-- Every connected graph on `2` vertices is isomorphic to `cycleGraph 2`. -/
theorem Connected.nonempty_iso_cycleGraph_two_of_card_eq_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hcard : Fintype.card V = 2) :
    Nonempty (G ≃g cycleGraph 2) := by
  have htop : G = ⊤ := connected_eq_top_of_card_eq_two hconn hcard
  refine ⟨{ toEquiv := Fintype.equivFinOfCardEq hcard, map_rel_iff' := fun {a b} ↦ ?_ }⟩
  simp [htop, cycleGraph_two_eq_top]

/-- Every connected graph on `2` vertices is `1`-regular. -/
theorem Connected.isRegularOfDegree_one_of_card_eq_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hcard : Fintype.card V = 2) :
    G.IsRegularOfDegree 1 := by
  classical
  intro v
  have htop : G = ⊤ := connected_eq_top_of_card_eq_two hconn hcard
  subst htop
  have hnbr : (⊤ : SimpleGraph V).neighborFinset v = Finset.univ.erase v := by
    ext w
    simp [ne_comm]
  rw [← card_neighborFinset_eq_degree, hnbr, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, hcard]

/-- Every connected graph on `2` vertices has minimal Grover period `2`. -/
theorem Connected.isGroverPeriodicWith_two_of_card_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hcard : Fintype.card V = 2) :
    G.IsGroverPeriodicWith 2 := by
  obtain ⟨e⟩ := Connected.nonempty_iso_cycleGraph_two_of_card_eq_two hconn hcard
  exact (e.isGroverPeriodicWith_iff 2).mpr isGroverPeriodicWith_cycleGraph_two

/-- A connected `1`-regular finite graph has exactly `2` vertices. -/
theorem Connected.card_eq_two_of_isRegularOfDegree_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree 1) : Fintype.card V = 2 := by
  classical
  obtain ⟨v₀⟩ := hconn.nonempty
  obtain ⟨v₁, hadj01, huniq0⟩ := degree_eq_one_iff_existsUnique_adj.mp (hreg.degree_eq v₀)
  have hne01 : v₀ ≠ v₁ := hadj01.ne
  obtain ⟨_, _, huniq1⟩ := degree_eq_one_iff_existsUnique_adj.mp (hreg.degree_eq v₁)
  have hadj1_eq : ∀ w : V, G.Adj v₁ w → w = v₀ := fun w hw ↦
    (huniq1 w hw).trans (huniq1 v₀ hadj01.symm).symm
  have hall : ∀ x : V, x = v₀ ∨ x = v₁ := fun x ↦ by
    obtain ⟨p⟩ := hconn v₀ x
    have hwalk : ∀ {a b : V} (q : G.Walk a b), a = v₀ ∨ a = v₁ → b = v₀ ∨ b = v₁ := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons a c b hac _ ih =>
        intro ha
        refine ih ?_
        rcases ha with rfl | rfl
        · exact Or.inr (huniq0 c hac)
        · exact Or.inl (hadj1_eq c hac)
    exact hwalk p (Or.inl rfl)
  have huniv : (Finset.univ : Finset V) = {v₀, v₁} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hall x
  rw [← Finset.card_univ, huniv, Finset.card_pair hne01]

/-- Every connected `1`-regular finite graph is isomorphic to `cycleGraph 2`. -/
theorem Connected.nonempty_iso_cycleGraph_two_of_isRegularOfDegree_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree 1) : Nonempty (G ≃g cycleGraph 2) :=
  Connected.nonempty_iso_cycleGraph_two_of_card_eq_two hconn
    (Connected.card_eq_two_of_isRegularOfDegree_one hconn hreg)

/-- Every connected `1`-regular finite graph has minimal Grover period `2`. -/
theorem Connected.isGroverPeriodicWith_two_of_isRegularOfDegree_one {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree 1) : G.IsGroverPeriodicWith 2 :=
  Connected.isGroverPeriodicWith_two_of_card_eq_two hconn
    (Connected.card_eq_two_of_isRegularOfDegree_one hconn hreg)

/-- A connected graph with minimal Grover period `τ ≠ 1` has at least `2` vertices. -/
theorem Connected.two_le_card_of_isGroverPeriodicWith_of_ne_one {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    {τ : ℕ} (hper : G.IsGroverPeriodicWith τ) (hτ : τ ≠ 1) : 2 ≤ Fintype.card V := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
  by_contra hlt
  have h1 : Fintype.card V = 1 := by omega
  exact hτ (hper.unique (isGroverPeriodicWith_one_of_card_eq_one G h1))

/-- A connected graph with minimal Grover period `2 * l` has at least `2` vertices. -/
theorem Connected.two_le_card_of_isGroverPeriodicWith_two_mul {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    {l : ℕ} (hper : G.IsGroverPeriodicWith (2 * l)) : 2 ≤ Fintype.card V :=
  Connected.two_le_card_of_isGroverPeriodicWith_of_ne_one hconn hper (by omega)

/-- Every nonempty `k`-regular graph with `1 ≤ k` has at least `2` vertices. -/
theorem two_le_card_of_isRegularOfDegree_pos {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k)
    (hk : 1 ≤ k) : 2 ≤ Fintype.card V := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hlt := G.degree_lt_card_verts v₀
  rw [hreg.degree_eq v₀] at hlt
  omega

/-- Every connected `k`-regular graph on at least `2` vertices satisfies `1 ≤ k`. -/
theorem Connected.one_le_degree_of_two_le_card_of_isRegularOfDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (h2 : 2 ≤ Fintype.card V)
    {k : ℕ} (hreg : G.IsRegularOfDegree k) : 1 ≤ k := by
  obtain ⟨v₀⟩ := hconn.nonempty
  have hpos := hconn.degree_pos_of_two_le_card h2 v₀
  rwa [hreg.degree_eq v₀] at hpos

/-- Every connected `k`-regular graph with minimal Grover period `τ > 2` satisfies `2 ≤ k`. -/
theorem Connected.two_le_degree_of_isGroverPeriodicWith_of_two_lt {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    {k : ℕ} (hreg : G.IsRegularOfDegree k) {τ : ℕ} (hper : G.IsGroverPeriodicWith τ)
    (hτ : 2 < τ) : 2 ≤ k := by
  have h2 := Connected.two_le_card_of_isGroverPeriodicWith_of_ne_one hconn hper (by omega)
  have h1 := Connected.one_le_degree_of_two_le_card_of_isRegularOfDegree hconn h2 hreg
  by_contra hk
  have hk1 : k = 1 := by omega
  subst hk1
  have h2per := Connected.isGroverPeriodicWith_two_of_isRegularOfDegree_one hconn hreg
  have hτ2 : τ = 2 := hper.unique h2per
  omega

end SmallGraphClassification

/-! ### 4. Cosine Spectrum Multiplicity Decomposition -/

section CosineSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma sum_map_sum_replicate {α : Type*} (s : Finset α) (c : α → ℕ) (g : α → ℝ)
    (f : ℝ → ℝ) :
    ((∑ i ∈ s, Multiset.replicate (c i) (g i)).map f).sum =
      ∑ i ∈ s, (c i : ℝ) * f (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
      Multiset.sum_replicate, nsmul_eq_mul, ih, Finset.sum_insert ha]

/-- Under minimal Grover period `2 * l` on a connected graph, the eigenvalue multiset of `T(G)`
decomposes over `Complex.cyclotomicCos (2 * l) j` for `j ∈ Finset.range (l + 1)`. -/
theorem Connected.roots_charpoly_symNormAdjMatrix_of_isGroverPeriodicWith
    (hconn : G.Connected) {l : ℕ} (hper : G.IsGroverPeriodicWith (2 * l)) :
    G.symNormAdjMatrix.charpoly.roots =
      ∑ j ∈ Finset.range (l + 1),
        Multiset.replicate
          (G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) j))
          (Complex.cyclotomicCos (2 * l) j) :=
  hconn.roots_charpoly_symNormAdjMatrix_eq_sum_cyclotomicCos_of_pow_eq_one
    (Connected.two_le_card_of_isGroverPeriodicWith_two_mul hconn hper)
    (by have := hper.pos; omega) hper.pow_eq_one

/-- On a connected graph with minimal Grover period `2 * l`, the multiplicity of
`Complex.cyclotomicCos (2 * l) 0 = 1` in `Spec(T(G))` is `1`. -/
theorem Connected.count_cyclotomicCos_zero_of_isGroverPeriodicWith
    (hconn : G.Connected) {l : ℕ} (hper : G.IsGroverPeriodicWith (2 * l)) :
    G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) 0) = 1 :=
  hconn.count_cyclotomicCos_zero_of_pow_eq_one
    (Connected.two_le_card_of_isGroverPeriodicWith_two_mul hconn hper) l

/-- On a connected graph with `2 ≤ |V|` and `0 < l`, the multiplicity of
`Complex.cyclotomicCos (2 * l) l = -1` in `Spec(T(G))` is at most `1`. -/
theorem Connected.count_cyclotomicCos_half_le_one (hconn : G.Connected)
    (h2 : 2 ≤ Fintype.card V) {l : ℕ} (hl : 0 < l) :
    G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) l) ≤ 1 := by
  classical
  rw [hconn.count_cyclotomicCos_half_of_pow_eq_one h2 hl]
  split_ifs <;> omega

/-- On a connected graph with minimal Grover period `2 * l`, the multiplicity of
`Complex.cyclotomicCos (2 * l) l = -1` in `Spec(T(G))` is `1` if `G` is bipartite and `0`
otherwise. -/
theorem Connected.count_cyclotomicCos_half_of_isGroverPeriodicWith [Decidable G.IsBipartite]
    (hconn : G.Connected) {l : ℕ} (hper : G.IsGroverPeriodicWith (2 * l)) :
    G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) l) =
      if G.IsBipartite then 1 else 0 :=
  hconn.count_cyclotomicCos_half_of_pow_eq_one
    (Connected.two_le_card_of_isGroverPeriodicWith_two_mul hconn hper) (by have := hper.pos; omega)

/-- On a connected graph with minimal Grover period `2 * l`, `G` is bipartite if and only if
`Complex.cyclotomicCos (2 * l) l = -1` has multiplicity `1` in `Spec(T(G))`. -/
theorem Connected.isBipartite_iff_count_cyclotomicCos_half_of_isGroverPeriodicWith
    (hconn : G.Connected) {l : ℕ} (hper : G.IsGroverPeriodicWith (2 * l)) :
    G.IsBipartite ↔
      G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) l) = 1 :=
  hconn.isBipartite_iff_count_cyclotomicCos_half_eq_one
    (Connected.two_le_card_of_isGroverPeriodicWith_two_mul hconn hper) (by have := hper.pos; omega)

/-- Total multiplicity identity: under `G.Connected`, `2 ≤ |V|`, `0 < l`, and
`G.groverMatrix ^ (2 * l) = 1`, the cosine multiplicities sum to `Fintype.card V`. -/
theorem Connected.sum_count_cyclotomicCos_eq_card (hconn : G.Connected)
    (h2 : 2 ≤ Fintype.card V) {l : ℕ} (hl : 0 < l) (hpow : G.groverMatrix ^ (2 * l) = 1) :
    ∑ j ∈ Finset.range (l + 1),
        G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) j) =
      Fintype.card V := by
  have hdec := hconn.roots_charpoly_symNormAdjMatrix_eq_sum_cyclotomicCos_of_pow_eq_one h2 hl hpow
  have hcard := congrArg Multiset.card hdec
  have hL : G.symNormAdjMatrix.charpoly.roots.card = Fintype.card V := by
    rw [G.isHermitian_symNormAdjMatrix.roots_charpoly_eq_eigenvalues, Multiset.card_map]
    simp
  have hR :
      (∑ j ∈ Finset.range (l + 1),
          Multiset.replicate
            (G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) j))
            (Complex.cyclotomicCos (2 * l) j)).card =
        ∑ j ∈ Finset.range (l + 1),
          G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) j) := by
    classical
    induction Finset.range (l + 1) using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Multiset.card_add, Multiset.card_replicate, ih,
        Finset.sum_insert ha]
  omega

/-- General spectral sum decomposition along cosine eigenvalues under `G.groverMatrix ^ (2 * l) = 1`
for `G.Connected`, `2 ≤ Fintype.card V`, and `0 < l`. -/
theorem Connected.sum_map_roots_charpoly_symNormAdjMatrix_eq_of_pow_eq_one (hconn : G.Connected)
    (h2 : 2 ≤ Fintype.card V) {l : ℕ} (hl : 0 < l) (hpow : G.groverMatrix ^ (2 * l) = 1)
    (f : ℝ → ℝ) :
    (G.symNormAdjMatrix.charpoly.roots.map f).sum =
      ∑ j ∈ Finset.range (l + 1),
        (G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) j) : ℝ) *
          f (Complex.cyclotomicCos (2 * l) j) := by
  conv_lhs =>
    rw [hconn.roots_charpoly_symNormAdjMatrix_eq_sum_cyclotomicCos_of_pow_eq_one h2 hl hpow]
  exact sum_map_sum_replicate (Finset.range (l + 1))
    (fun j ↦ G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) j))
    (fun j ↦ Complex.cyclotomicCos (2 * l) j) f

/-- First-moment (zero-trace) identity in the cosine spectrum: under `G.Connected`, `2 ≤ |V|`,
`0 < l`, and `G.groverMatrix ^ (2 * l) = 1`, the weighted cosine sum vanishes. -/
theorem Connected.sum_count_cyclotomicCos_mul_eq_zero (hconn : G.Connected)
    (h2 : 2 ≤ Fintype.card V) {l : ℕ} (hl : 0 < l) (hpow : G.groverMatrix ^ (2 * l) = 1) :
    ∑ j ∈ Finset.range (l + 1),
        (G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) j) : ℝ) *
          Complex.cyclotomicCos (2 * l) j = 0 := by
  have h := Connected.sum_map_roots_charpoly_symNormAdjMatrix_eq_of_pow_eq_one hconn h2 hl hpow id
  dsimp only [id_eq] at h
  rw [← h]
  simpa using sum_roots_charpoly_symNormAdjMatrix_eq_zero G

/-- Second-moment (handshaking) identity in the cosine spectrum: for a connected `k`-regular
graph (`0 < k`, `2 ≤ |V|`) with `G.groverMatrix ^ (2 * l) = 1` (`0 < l`), the weighted sum of
squared cosines equals `|V| / k`. -/
theorem Connected.sum_count_cyclotomicCos_mul_sq_of_regular (hconn : G.Connected)
    (h2 : 2 ≤ Fintype.card V) {k : ℕ} (hreg : G.IsRegularOfDegree k) (hk : 0 < k)
    {l : ℕ} (hl : 0 < l) (hpow : G.groverMatrix ^ (2 * l) = 1) :
    ∑ j ∈ Finset.range (l + 1),
        (G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) j) : ℝ) *
          Complex.cyclotomicCos (2 * l) j ^ 2 = (Fintype.card V : ℝ) / (k : ℝ) := by
  have h :=
    Connected.sum_map_roots_charpoly_symNormAdjMatrix_eq_of_pow_eq_one hconn h2 hl hpow (· ^ 2)
  rw [← h]
  exact sum_sq_roots_charpoly_symNormAdjMatrix_of_regular G hreg hk

/-- Full cosine spectrum decomposition for a connected `2 * l`-periodic graph (`lem:spec`): there
exist non-negative integer multiplicities `a : ℕ → ℕ` with `a 0 = 1`, `a l ≤ 1`,
`G.IsBipartite ↔ a l = 1`, total sum `Fintype.card V`, and weighted cosine sum `0`. -/
theorem Connected.exists_cosine_spectrum_of_isGroverPeriodicWith (hconn : G.Connected)
    {l : ℕ} (hper : G.IsGroverPeriodicWith (2 * l)) :
    ∃ a : ℕ → ℕ,
      a 0 = 1 ∧
      a l ≤ 1 ∧
      (G.IsBipartite ↔ a l = 1) ∧
      (∀ j, j ≤ l →
        a j = G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) j)) ∧
      G.symNormAdjMatrix.charpoly.roots =
        ∑ j ∈ Finset.range (l + 1),
          Multiset.replicate (a j) (Complex.cyclotomicCos (2 * l) j) ∧
      ∑ j ∈ Finset.range (l + 1), a j = Fintype.card V ∧
      ∑ j ∈ Finset.range (l + 1), (a j : ℝ) * Complex.cyclotomicCos (2 * l) j = 0 := by
  have hl : 0 < l := by have := hper.pos; omega
  have h2 := Connected.two_le_card_of_isGroverPeriodicWith_two_mul hconn hper
  refine ⟨fun j ↦ G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) j),
    Connected.count_cyclotomicCos_zero_of_isGroverPeriodicWith hconn hper,
    Connected.count_cyclotomicCos_half_le_one hconn h2 hl,
    Connected.isBipartite_iff_count_cyclotomicCos_half_of_isGroverPeriodicWith hconn hper,
    fun _ _ ↦ rfl,
    Connected.roots_charpoly_symNormAdjMatrix_of_isGroverPeriodicWith hconn hper,
    Connected.sum_count_cyclotomicCos_eq_card hconn h2 hl hper.pow_eq_one,
    Connected.sum_count_cyclotomicCos_mul_eq_zero hconn h2 hl hper.pow_eq_one⟩

end CosineSpectrum

/-! ### 5. Galois-Orbit Multiplicity Invariance and Bipartite Spectral Symmetry -/

section GaloisAndBipartiteSymmetry

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Galois-orbit multiplicity invariance**: for any `k`-regular graph `G`, if `(y : ℂ)` lies in
`Complex.cyclotomicGalOrbit n (x : ℂ)`, then `y` and `x` have equal multiplicities as roots of
`G.symNormAdjMatrix.charpoly`. -/
theorem count_roots_symNormAdjMatrix_eq_of_mem_cyclotomicGalOrbit (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) {n : ℕ} {x y : ℝ}
    (hy : (y : ℂ) ∈ Complex.cyclotomicGalOrbit n (x : ℂ)) :
    G.symNormAdjMatrix.charpoly.roots.count y = G.symNormAdjMatrix.charpoly.roots.count x := by
  obtain ⟨p, hp⟩ := G.exists_rat_charpoly_symNormAdjMatrix_of_regular hreg
  have hcomp : Complex.ofRealHom.comp (algebraMap ℚ ℝ) = algebraMap ℚ ℂ :=
    RingHom.ext fun q ↦ by simp
  rw [hp, Polynomial.count_roots, Polynomial.count_roots,
    Polynomial.eq_rootMultiplicity_map Complex.ofRealHom.injective y,
    Polynomial.eq_rootMultiplicity_map Complex.ofRealHom.injective x,
    ← Polynomial.count_roots, ← Polynomial.count_roots, Polynomial.map_map, hcomp]
  exact Complex.count_roots_map_eq_of_mem_cyclotomicGalOrbit p hy

/-- For any finite bipartite graph `G`, `-G.symNormAdjMatrix` has the same characteristic polynomial
as `G.symNormAdjMatrix`. -/
theorem IsBipartite.charpoly_neg_symNormAdjMatrix {G : SimpleGraph V} [DecidableRel G.Adj]
    (hbip : G.IsBipartite) : (-G.symNormAdjMatrix).charpoly = G.symNormAdjMatrix.charpoly := by
  obtain ⟨c⟩ := hbip
  let s : V → ℝ := fun v ↦ if c v = 0 then 1 else -1
  let D : Matrix V V ℝ := Matrix.diagonal s
  have hDD : D * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext v
    dsimp only [s]
    split_ifs <;> norm_num
  have hconj : D * G.symNormAdjMatrix * D = -G.symNormAdjMatrix := by
    ext u v
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply, G.symNormAdjMatrix_apply]
    by_cases huv : G.Adj u v
    · have hne : c u ≠ c v := c.valid huv
      have hs : s u * s v = -1 := by
        dsimp only [s]
        rcases eq_or_ne (c u) 0 with h1 | h1 <;> rcases eq_or_ne (c v) 0 with h2 | h2
        · exact absurd (h1.trans h2.symm) hne
        · simp [h1, h2]
        · simp [h1, h2]
        · exact absurd (by omega : c u = c v) hne
      simp only [huv, ↓reduceIte]
      calc s u * (Real.sqrt (G.degree u) * Real.sqrt (G.degree v))⁻¹ * s v
          = (s u * s v) * (Real.sqrt (G.degree u) * Real.sqrt (G.degree v))⁻¹ := by ring
        _ = -(Real.sqrt (G.degree u) * Real.sqrt (G.degree v))⁻¹ := by rw [hs, neg_one_mul]
    · simp [huv]
  rw [← hconj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hDD, Matrix.one_mul]

/-- For any finite bipartite graph `G`, the eigenvalues `-t` and `t` occur with equal multiplicity
in `G.symNormAdjMatrix.charpoly.roots`. -/
theorem IsBipartite.count_roots_charpoly_symNormAdjMatrix_neg {G : SimpleGraph V}
    [DecidableRel G.Adj] (hbip : G.IsBipartite) (t : ℝ) :
    G.symNormAdjMatrix.charpoly.roots.count (-t) =
      G.symNormAdjMatrix.charpoly.roots.count t := by
  let A := G.symNormAdjMatrix
  let hA := G.isHermitian_symNormAdjMatrix
  have hneg_char : (-A).charpoly =
      (-1 : ℝ[X]) ^ Fintype.card V * Polynomial.comp A.charpoly (-Polynomial.X) := by
    rw [Matrix.charpoly, Matrix.charpoly]
    have hmat :
        (-A).charmatrix = -(A.charmatrix.map (Polynomial.compRingHom (-Polynomial.X))) := by
      refine Matrix.ext fun a b ↦ ?_
      by_cases hab : a = b
      · subst hab
        simp [Matrix.charmatrix_apply_eq]
        ring
      · simp [Matrix.charmatrix_apply_ne, hab]
    rw [hmat, Matrix.det_neg, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rfl
  have hprod : (-A).charpoly = ∏ k : V, (Polynomial.X - Polynomial.C (-hA.eigenvalues k)) := by
    rw [hneg_char, hA.charpoly_eq, Polynomial.prod_comp]
    have hpow : (-1 : ℝ[X]) ^ Fintype.card V = ∏ _k : V, (-1 : ℝ[X]) := by simp
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, RCLike.ofReal_real_eq_id,
      id_eq, map_neg]
    ring
  have hneg_roots : (-A).charpoly.roots = A.charpoly.roots.map Neg.neg := by
    rw [hprod, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦
      Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    rw [hA.roots_charpoly_eq_eigenvalues, Multiset.map_map]
    simp
  have hroots_eq : A.charpoly.roots = A.charpoly.roots.map Neg.neg := by
    calc A.charpoly.roots = (-A).charpoly.roots := congrArg Polynomial.roots
          (IsBipartite.charpoly_neg_symNormAdjMatrix hbip).symm
      _ = A.charpoly.roots.map Neg.neg := hneg_roots
  calc A.charpoly.roots.count (-t)
      = (A.charpoly.roots.map Neg.neg).count (-t) := congrArg (Multiset.count (-t)) hroots_eq
    _ = A.charpoly.roots.count t := Multiset.count_map_eq_count' Neg.neg _ neg_injective t

/-- Bipartite cosine multiplicity symmetry: for any finite bipartite graph `G` and `j ≤ l`
(`0 < l`), `Complex.cyclotomicCos (2 * l) ↑(l - j)` and `Complex.cyclotomicCos (2 * l) j` have
the same multiplicity as roots of `G.symNormAdjMatrix.charpoly`. -/
theorem IsBipartite.count_roots_symNormAdjMatrix_cyclotomicCos_sub {G : SimpleGraph V}
    [DecidableRel G.Adj] (hbip : G.IsBipartite) {l j : ℕ} (hl : 0 < l) (hj : j ≤ l) :
    G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) ((l - j : ℕ) : ℤ)) =
      G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) j) := by
  rw [Complex.cyclotomicCos_two_mul_sub_nat hl.ne' hj,
    IsBipartite.count_roots_charpoly_symNormAdjMatrix_neg hbip]

end GaloisAndBipartiteSymmetry

/-! ### 6. Connected 2-Regular Cycle Graph Bridge -/

section TwoRegularBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every connected `2`-regular finite graph has minimal Grover period `Fintype.card V`. -/
theorem Connected.isGroverPeriodicWith_of_isRegularOfDegree_two {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hreg : G.IsRegularOfDegree 2) :
    G.IsGroverPeriodicWith (Fintype.card V) := by
  obtain ⟨h3, ⟨e⟩⟩ := nonempty_iso_cycleGraph_of_connected_of_isRegularOfDegree_two hconn hreg
  exact (e.isGroverPeriodicWith_iff (Fintype.card V)).mpr (isGroverPeriodicWith_cycleGraph h3)

/-- A connected `2`-regular finite graph with minimal Grover period `τ` satisfies `3 ≤ τ` and is
isomorphic to `cycleGraph τ`. -/
theorem Connected.nonempty_iso_cycleGraph_of_two_regular_of_isGroverPeriodicWith
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree 2) {τ : ℕ} (hper : G.IsGroverPeriodicWith τ) :
    3 ≤ τ ∧ Nonempty (G ≃g cycleGraph τ) := by
  have hτ : Fintype.card V = τ :=
    (Connected.isGroverPeriodicWith_of_isRegularOfDegree_two hconn hreg).unique hper
  subst hτ
  exact nonempty_iso_cycleGraph_of_connected_of_isRegularOfDegree_two hconn hreg

end TwoRegularBridge

end SimpleGraph

end Papers.arxiv_2307_13227
