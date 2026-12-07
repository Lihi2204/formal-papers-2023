module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikash Bhattacharjya, Hermie Monterde,
   Hiranmoy Pal, "Quantum walks on blow-up graphs", arXiv:2308.13887 (v2),
   https://arxiv.org/abs/2308.13887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import Papers.arxiv_2308_13887.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Path Graph Spectral Projections, Eigenvalue Supports, and Blow-Up PGST Criteria

This module develops the explicit sine-eigenvector spectral projections and vertex eigenvalue
support formula (`\eqref{supp}`) for `pathGraph n`, together with shared Kronecker-independence
and odd integer-relation criteria for pretty good state transfer (PGST) in two-fold blow-ups
`blowUp 2 G` from Sections 5 and 8 of Bikash Bhattacharjya, Hermie Monterde, and Hiranmoy Pal,
*Quantum walks on blow-up graphs* (`arXiv:2308.13887v2`).

## Main declarations

- **Path graph spectral projections & supports (`\eqref{supp}`)**:
  `Papers.arxiv_2308_13887.pathSinVec`,
  `Papers.arxiv_2308_13887.pathSinVec_def`,
  `Papers.arxiv_2308_13887.pathSinVec_apply`,
  `Papers.arxiv_2308_13887.adjMatrix_mulVec_pathSinVec`,
  `Papers.arxiv_2308_13887.pathSinVec_ne_zero`,
  `Papers.arxiv_2308_13887.count_roots_charpoly_pathGraph`,
  `Papers.arxiv_2308_13887.spectralProj_pathGraph_apply`,
  `Papers.arxiv_2308_13887.eigenvalueSupport_pathGraph_iff`,
  `Papers.arxiv_2308_13887.mem_eigenvalueSupport_pathGraph_iff_exists`,
  `Papers.arxiv_2308_13887.zero_mem_eigenvalueSupport_pathGraph_iff`,
  `Papers.arxiv_2308_13887.pathAdjEigenvalue_symm`,
  `Papers.arxiv_2308_13887.pathAdjEigenvalue_mem_pm_half`.
- **Shared Kronecker and odd-relation PGST criteria for `blowUp 2 G`**:
  `Papers.arxiv_2308_13887.norm_exp_I_mul_sub_exp_I_mul_le`,
  `Papers.arxiv_2308_13887.not_hasPrettyGoodStateTransfer_blowUp_two_of_zero_mem_support`,
  `Papers.arxiv_2308_13887.not_hasPrettyGoodStateTransfer_blowUp_two_of_odd_int_relation`,
  `Papers.arxiv_2308_13887.hasPGST_blowUp_two_of_pm_linearIndependent_add_rel`
  (and `hasPrettyGoodStateTransfer_blowUp_two_of_support_subset_pm_linearIndependent`).

## Source correspondence

Corresponds to `arXiv_Version_2.tex` (`arXiv:2308.13887v2`),
Section 8 (`\eqref{supp}`) and Section 5 (Kronecker/odd-relation criteria for PGST).

## Formalization Notes

None.
-/

public section

open Filter SimpleGraph
open scoped Kronecker Matrix Topology

namespace Papers.arxiv_2308_13887

/-! ### 1. Path Graph Spectral Projections and Eigenvalue Supports (`\eqref{supp}`) -/

section PathSupport

/-- The `j`-th sine eigenvector `u ↦ sin((u + 1)(j + 1)π / (n + 1))` of `pathGraph n`. -/
noncomputable def pathSinVec (n : ℕ) (j : Fin n) (u : Fin n) : ℝ :=
  Real.sin (((u.val : ℝ) + 1) * ((j.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))

/-- Definitional expansion of `pathSinVec`. -/
theorem pathSinVec_def (n : ℕ) (j : Fin n) :
    pathSinVec n j = fun u : Fin n ↦
      Real.sin (((u.val : ℝ) + 1) * ((j.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) := by
  rfl

/-- Entrywise formula for `pathSinVec`. -/
@[simp, grind =]
theorem pathSinVec_apply (n : ℕ) (j u : Fin n) :
    pathSinVec n j u =
      Real.sin (((u.val : ℝ) + 1) * ((j.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) := by
  rfl

/-- `pathSinVec n j` is an eigenvector of `(pathGraph n).adjMatrix ℝ` with eigenvalue
`pathAdjEigenvalue n j`. -/
theorem adjMatrix_mulVec_pathSinVec (n : ℕ) (j : Fin n) :
    (pathGraph n).adjMatrix ℝ *ᵥ pathSinVec n j = pathAdjEigenvalue n j • pathSinVec n j := by
  ext u
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, pathAdjEigenvalue_apply]
  let α : ℝ := ((j.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)
  have hsum : ∑ v : Fin n, (pathGraph n).adjMatrix ℝ u v * pathSinVec n j v =
      Real.sin ((u.val : ℝ) * α) + Real.sin (((u.val : ℝ) + 2) * α) := by
    have hsplit : ∑ v : Fin n, (pathGraph n).adjMatrix ℝ u v * pathSinVec n j v =
        (if h : 0 < u.val then pathSinVec n j ⟨u.val - 1, by omega⟩ else 0) +
        (if h : u.val + 1 < n then pathSinVec n j ⟨u.val + 1, h⟩ else 0) := by
      have hterm : ∀ v : Fin n, (pathGraph n).adjMatrix ℝ u v * pathSinVec n j v =
          (if v.val + 1 = u.val then pathSinVec n j v else 0) +
          (if u.val + 1 = v.val then pathSinVec n j v else 0) := fun v ↦ by
        by_cases h1 : v.val + 1 = u.val <;> by_cases h2 : u.val + 1 = v.val
        · omega
        · have hadj : (pathGraph n).Adj u v := pathGraph_adj.mpr (Or.inr h1)
          simp [adjMatrix_apply, hadj, h1, h2]
        · have hadj : (pathGraph n).Adj u v := pathGraph_adj.mpr (Or.inl h2)
          simp [adjMatrix_apply, hadj, h1, h2]
        · have hnadj : ¬ (pathGraph n).Adj u v := by rw [pathGraph_adj]; omega
          simp [adjMatrix_apply, hnadj, h1, h2]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      · split_ifs with h0
        · rw [Finset.sum_eq_single ⟨u.val - 1, by omega⟩]
          · simp [show u.val - 1 + 1 = u.val by omega]
          · intro v _ hv
            exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp at h ⊢; omega)) hv
          · intro h; exact absurd (Finset.mem_univ _) h
        · exact Finset.sum_eq_zero fun v _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
      · split_ifs with hn
        · rw [Finset.sum_eq_single ⟨u.val + 1, hn⟩]
          · simp
          · intro v _ hv
            exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp at h ⊢; omega)) hv
          · intro h; exact absurd (Finset.mem_univ _) h
        · exact Finset.sum_eq_zero fun v _ ↦ ite_eq_right_iff.mpr fun h ↦ by
            have := v.isLt; omega
    rw [hsplit]; congr 1
    · split_ifs with h0
      · simp only [pathSinVec_apply, α, Nat.cast_sub (Nat.succ_le_of_lt h0), Nat.cast_one]
        congr 1; ring
      · have hu0 : u.val = 0 := by omega
        simp [hu0]
    · split_ifs with hn
      · simp only [pathSinVec_apply, α, Nat.cast_add, Nat.cast_one]; congr 1; ring
      · have hun : u.val + 1 = n := by omega
        have hcast : (u.val : ℝ) + 2 = (n : ℝ) + 1 := by
          have h1 : ((u.val + 1 : ℕ) : ℝ) = (n : ℝ) := congrArg Nat.cast hun
          push_cast at h1; linarith
        have hn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
        rw [hcast, show ((n : ℝ) + 1) * α = ((j.val + 1 : ℕ) : ℝ) * Real.pi by
          dsimp only [α]; push_cast; field_simp, Real.sin_nat_mul_pi]
  rw [hsum, show (u.val : ℝ) * α = ((u.val : ℝ) + 1) * α - α by ring,
    show ((u.val : ℝ) + 2) * α = ((u.val : ℝ) + 1) * α + α by ring, Real.sin_sub, Real.sin_add]
  simp only [pathSinVec_apply, show ((u.val : ℝ) + 1) * ((j.val : ℝ) + 1) * Real.pi /
    ((n : ℝ) + 1) = ((u.val : ℝ) + 1) * α by dsimp only [α]; ring]
  ring

/-- The sine eigenvector `pathSinVec n j` is nonzero for every `j : Fin n`. -/
theorem pathSinVec_ne_zero (n : ℕ) (j : Fin n) : pathSinVec n j ≠ 0 := by
  intro h0
  have hval := congrFun h0 ⟨0, j.pos⟩
  simp only [pathSinVec_apply, Nat.cast_zero, zero_add, one_mul, Pi.zero_apply] at hval
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hpos : 0 < ((j.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) := by positivity
  have hlt : ((j.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) < Real.pi := by
    rw [div_lt_iff₀ hn_pos]
    have hlt' : (j.val : ℝ) + 1 < (n : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ j.isLt
    nlinarith [Real.pi_pos]
  exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hpos hlt) hval

/-- Every eigenvalue `pathAdjEigenvalue n j` of `pathGraph n` has algebraic multiplicity `1`. -/
theorem count_roots_charpoly_pathGraph (n : ℕ) (j : Fin n) :
    ((pathGraph n).adjMatrix ℝ).charpoly.roots.count (pathAdjEigenvalue n j) = 1 := by
  rw [(pathGraph n).roots_charpoly_adjMatrix_real, Multiset.count_map]
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (Fintype.card_fin n)
  have heig : ∀ k : Fin (Fintype.card (Fin n)),
      (pathGraph n).adjEigenvalues k = pathAdjEigenvalue n (e k) := by
    intro k
    have hk := adjEigenvalues_pathGraph_eq_pathAdjEigenvalue n (e k)
    have hcast : Fin.cast (Fintype.card_fin n).symm (e k) = k := Fin.ext rfl
    rwa [hcast] at hk
  have hfilter : Finset.univ.val.filter
      (fun k : Fin (Fintype.card (Fin n)) ↦
        pathAdjEigenvalue n j = (pathGraph n).adjEigenvalues k) = {e.symm j} := by
    change (Finset.univ.filter (fun k ↦
      pathAdjEigenvalue n j = (pathGraph n).adjEigenvalues k)).val =
      ({e.symm j} : Finset _).val
    congr 1; ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, heig,
      (pathAdjEigenvalue_strictAnti n).injective.eq_iff]
    exact ⟨fun h ↦ e.injective (by simp [h]), fun h ↦ by simp [h]⟩
  rw [hfilter, Multiset.card_singleton]

/-- Explicit rank-one spectral projection entry formula for `pathGraph n` at
`pathAdjEigenvalue n j`. -/
theorem spectralProj_pathGraph_apply (n : ℕ) (j u w : Fin n) :
    (pathGraph n).spectralProj (pathAdjEigenvalue n j) u w =
      pathSinVec n j u * pathSinVec n j w / (pathSinVec n j ⬝ᵥ pathSinVec n j) :=
  (pathGraph n).spectralProj_apply_of_count_roots_eq_one
    (count_roots_charpoly_pathGraph n j) (pathSinVec_ne_zero n j)
    (adjMatrix_mulVec_pathSinVec n j) u w

private lemma sin_nat_mul_pi_div_eq_zero_iff {m N : ℕ} (hN : 0 < N) :
    Real.sin ((m : ℝ) * Real.pi / (N : ℝ)) = 0 ↔ N ∣ m := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hk1 : (k : ℝ) * (N : ℝ) = (m : ℝ) := by
      have hmul := congrArg (fun x : ℝ ↦ x * (N : ℝ) / Real.pi) hk
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi, hN_ne] at hmul; linarith
    have hk2 : k * (N : ℤ) = (m : ℤ) := by exact_mod_cast hk1
    exact Int.ofNat_dvd.mp ⟨k, by linarith⟩
  · rintro ⟨k, rfl⟩
    exact ⟨(k : ℤ), by push_cast; field_simp [hN_ne]⟩

/-- **Equation (`\eqref{supp}`, `[Bommel2019, Lemma 3.3.6]`)**: For `u, j : Fin n`,
`pathAdjEigenvalue n j ∈ (pathGraph n).eigenvalueSupport u` if and only if
`¬ ((n + 1) ∣ (u.val + 1) * (j.val + 1))`. -/
theorem eigenvalueSupport_pathGraph_iff (n : ℕ) (u j : Fin n) :
    pathAdjEigenvalue n j ∈ (pathGraph n).eigenvalueSupport u ↔
      ¬ ((n + 1) ∣ (u.val + 1) * (j.val + 1)) := by
  rw [(pathGraph n).mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero,
    spectralProj_pathGraph_apply]
  have hdot_pos : 0 < pathSinVec n j ⬝ᵥ pathSinVec n j := by
    rw [dotProduct]
    refine Finset.sum_pos' (fun v _ ↦ mul_self_nonneg _) ?_
    obtain ⟨v, hv⟩ := Function.ne_iff.mp (pathSinVec_ne_zero n j)
    exact ⟨v, Finset.mem_univ v, mul_self_pos.mpr hv⟩
  have hdiv : pathSinVec n j u * pathSinVec n j u / (pathSinVec n j ⬝ᵥ pathSinVec n j) ≠ 0 ↔
      pathSinVec n j u ≠ 0 := by
    rw [ne_eq, div_eq_zero_iff, mul_self_eq_zero]; simp [ne_of_gt hdot_pos]
  rw [hdiv, not_iff_not, pathSinVec_apply,
    show (((u.val : ℝ) + 1) * ((j.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) =
      ((((u.val + 1) * (j.val + 1) : ℕ) : ℝ) * Real.pi / ((n + 1 : ℕ) : ℝ)) by
      push_cast; ring]
  exact sin_nat_mul_pi_div_eq_zero_iff (Nat.succ_pos n)

/-- Membership in `(pathGraph n).eigenvalueSupport u` in terms of an explicit index `j : Fin n`
satisfying `pathAdjEigenvalue n j = θ` and `¬ ((n + 1) ∣ (u.val + 1) * (j.val + 1))`. -/
theorem mem_eigenvalueSupport_pathGraph_iff_exists (n : ℕ) (u : Fin n) (θ : ℝ) :
    θ ∈ (pathGraph n).eigenvalueSupport u ↔
      ∃ j : Fin n, pathAdjEigenvalue n j = θ ∧ ¬ ((n + 1) ∣ (u.val + 1) * (j.val + 1)) := by
  constructor
  · intro hθ
    have hroot := (pathGraph n).eigenvalueSupport_subset_roots u hθ
    rw [Multiset.mem_toFinset, (pathGraph n).roots_charpoly_adjMatrix_real,
      Multiset.mem_map] at hroot
    obtain ⟨k, _, hkeq⟩ := hroot; subst hkeq
    let e : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (Fintype.card_fin n)
    have heq : (pathGraph n).adjEigenvalues k = pathAdjEigenvalue n (e k) := by
      have hk := adjEigenvalues_pathGraph_eq_pathAdjEigenvalue n (e k)
      have hcast : Fin.cast (Fintype.card_fin n).symm (e k) = k := Fin.ext rfl
      rwa [hcast] at hk
    rw [heq] at hθ ⊢
    exact ⟨e k, rfl, (eigenvalueSupport_pathGraph_iff n u (e k)).mp hθ⟩
  · rintro ⟨j, rfl, hdvd⟩
    exact (eigenvalueSupport_pathGraph_iff n u j).mpr hdvd

/-- Zero belongs to `(pathGraph n).eigenvalueSupport u` if and only if `n` is odd and `u.val`
is even (i.e. 1-based vertex index `u.val + 1` is odd). -/
theorem zero_mem_eigenvalueSupport_pathGraph_iff (n : ℕ) (u : Fin n) :
    (0 : ℝ) ∈ (pathGraph n).eigenvalueSupport u ↔ Odd n ∧ Even u.val := by
  rw [mem_eigenvalueSupport_pathGraph_iff_exists]
  constructor
  · rintro ⟨j, hj0, hdvd⟩
    simp only [pathAdjEigenvalue_apply, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at hj0
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hpos : 0 < ((j.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) := by positivity
    have hlt : ((j.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) < Real.pi := by
      rw [div_lt_iff₀ hn_pos]
      have hlt' : (j.val : ℝ) + 1 < (n : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ j.isLt
      nlinarith [Real.pi_pos]
    have hhalf : ((j.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) = Real.pi / 2 := by
      rcases lt_trichotomy (((j.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)) (Real.pi / 2) with
        hlt2 | heq2 | hgt2
      · exact absurd hj0 (ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt2⟩))
      · exact heq2
      · have hpos' := Real.cos_pos_of_mem_Ioo
          (⟨by linarith, by linarith⟩ :
            Real.pi - ((j.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) ∈
              Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
        rw [Real.cos_pi_sub] at hpos'; linarith
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hidx_real : (2 : ℝ) * ((j.val : ℝ) + 1) = (n : ℝ) + 1 := by
      field_simp [hpi] at hhalf; linarith
    have hidx : 2 * (j.val + 1) = n + 1 := by exact_mod_cast hidx_real
    refine ⟨⟨j.val, by omega⟩, ?_⟩
    rw [← Nat.not_odd_iff_even]
    intro ⟨m, hm⟩
    apply hdvd; refine ⟨m + 1, ?_⟩
    rw [← hidx, show u.val + 1 = 2 * (m + 1) by omega]; ring
  · rintro ⟨⟨m, rfl⟩, heven_u⟩
    let j : Fin (2 * m + 1) := ⟨m, by omega⟩
    refine ⟨j, ?_, ?_⟩
    · simp only [pathAdjEigenvalue_apply, j]
      rw [show ((m : ℝ) + 1) * Real.pi / (((2 * m + 1 : ℕ) : ℝ) + 1) = Real.pi / 2 by
        push_cast; field_simp; ring, Real.cos_pi_div_two, mul_zero]
    · intro hdvd
      have hdvd' : 2 * (m + 1) ∣ (u.val + 1) * (m + 1) := by
        simpa [j, show 2 * m + 1 + 1 = 2 * (m + 1) by ring] using hdvd
      have h2 : 2 ∣ u.val + 1 := (Nat.mul_dvd_mul_iff_right (Nat.succ_pos m)).mp hdvd'
      obtain ⟨k, hk⟩ := heven_u; omega

/-- Spectral symmetry of `pathAdjEigenvalue n`: reversing `j ↦ n - 1 - j` negates the
eigenvalue. -/
theorem pathAdjEigenvalue_symm (n : ℕ) (j : Fin n) :
    pathAdjEigenvalue n ⟨n - 1 - j.val, by omega⟩ = -pathAdjEigenvalue n j := by
  have hj := j.isLt
  simp only [pathAdjEigenvalue_apply]
  rw [show (((n - 1 - j.val : ℕ) : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) =
    Real.pi - ((j.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    have hn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp; ring, Real.cos_pi_sub]
  ring

/-- Every non-zero `pathAdjEigenvalue n j` equals `± 2 cos (π (k + 1) / (n + 1))` for some
`k < K` whenever `n / 2 ≤ K`. -/
theorem pathAdjEigenvalue_mem_pm_half {n K : ℕ} (hK : n / 2 ≤ K) (j : Fin n)
    (hj_mid : Odd n → j.val ≠ n / 2) :
    ∃ k : Fin K,
      pathAdjEigenvalue n j =
        2 * Real.cos (Real.pi * ((k.val : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)) ∨
      pathAdjEigenvalue n j =
        -(2 * Real.cos (Real.pi * ((k.val : ℝ) + 1) / ((n + 1 : ℕ) : ℝ))) := by
  have hj := j.isLt
  by_cases hlt : j.val < K
  · refine ⟨⟨j.val, hlt⟩, Or.inl ?_⟩
    simp only [pathAdjEigenvalue_apply]; push_cast; congr 1; ring
  · have hge : n - 1 - j.val < K := by
      rcases Nat.even_or_odd n with hev | hodd
      · obtain ⟨m, rfl⟩ := hev; omega
      · have hne := hj_mid hodd; obtain ⟨m, rfl⟩ := hodd; omega
    refine ⟨⟨n - 1 - j.val, hge⟩, Or.inr ?_⟩
    rw [← neg_neg (pathAdjEigenvalue n j), ← pathAdjEigenvalue_symm n j]
    simp only [pathAdjEigenvalue_apply, neg_inj]; push_cast; congr 1; ring

end PathSupport

/-! ### 2. Shared Kronecker and Odd-Relation PGST Criteria for `blowUp 2 G` -/

section BlowUpPGSTCriteria

/-- Chord bound on the unit circle: `‖exp (i x) - exp (i y)‖ ≤ |x - y|`. -/
theorem norm_exp_I_mul_sub_exp_I_mul_le (x y : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))‖ ≤ |x - y| := by
  have hident : Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ)) =
      2 * Complex.I * Complex.sin (((x - y) / 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((x + y) / 2 : ℝ) : ℂ)) := by
    rw [Complex.sin]
    set z : ℂ := (((x - y) / 2 : ℝ) : ℂ)
    have he1 : Complex.exp (z * Complex.I) *
        Complex.exp (Complex.I * (((x + y) / 2 : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (x : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; dsimp [z]; push_cast; ring
    have he2 : Complex.exp (-z * Complex.I) *
        Complex.exp (Complex.I * (((x + y) / 2 : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (y : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; dsimp [z]; push_cast; ring
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    calc Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))
        = (Complex.exp (z * Complex.I) - Complex.exp (-z * Complex.I)) *
            Complex.exp (Complex.I * (((x + y) / 2 : ℝ) : ℂ)) := by
          rw [sub_mul, he1, he2]
      _ = 2 * Complex.I * ((Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) *
            Complex.I / 2) * Complex.exp (Complex.I * (((x + y) / 2 : ℝ) : ℂ)) := by
          have : 2 * Complex.I * ((Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) *
              Complex.I / 2) = Complex.exp (z * Complex.I) - Complex.exp (-z * Complex.I) := by
            linear_combination
              (Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) * hI2
          rw [this]
  rw [hident, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
    ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs,
    show Complex.I * (((x + y) / 2 : ℝ) : ℂ) = (((x + y) / 2 : ℝ) : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  have hsin : |Real.sin ((x - y) / 2)| ≤ |(x - y) / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin; linarith

/-- Sufficient Kronecker-independence criterion for PGST in `blowUp 2 G`: if every `θ ∈ σ_u(G)`
lies in `±{β_i}` where `{1} ∪ {β_i}` is `ℚ`-linearly independent, then `blowUp 2 G` admits PGST
between `(0, u)` and `(1, u)`. -/
theorem hasPrettyGoodStateTransfer_blowUp_two_of_support_subset_pm_linearIndependent
    {V ι : Type*} [Fintype V] [DecidableEq V] [Finite ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V)
    (β : ι → ℝ) (hli : LinearIndependent ℚ (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) β))
    (hspan : ∀ θ ∈ G.eigenvalueSupport u, ∃ i : ι, θ = β i ∨ θ = -β i) :
    (blowUp 2 G).HasPrettyGoodStateTransfer (0, u) (1, u) := by
  have := Fintype.ofFinite ι
  rw [SimpleGraph.hasPrettyGoodStateTransfer_iff_exists_phase_forall]
  have h01 : ((0 : ZMod 2), u) ≠ (1, u) := fun h ↦ by cases h
  refine ⟨h01, -1, by simp, fun ε hε ↦ ?_⟩
  let δ : ℝ := min (1 / 4) (ε / (2 * Real.pi))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  obtain ⟨q, p, hp⟩ := kronecker_approx_of_linearIndependent β (fun _ ↦ 1 / 2) hli hδ
  refine ⟨(q : ℝ) * Real.pi, ?_⟩
  rw [quantumWalk_blowUp_apply_of_ne (le_rfl : 2 ≤ 2) G ((q : ℝ) * Real.pi)
    (by decide : (0 : ZMod 2) ≠ 1) u]
  have hsum_diag : ∑ θ ∈ G.eigenvalueSupport u, (G.spectralProj θ u u : ℂ) = 1 := by
    exact_mod_cast G.sum_spectralProj_eigenvalueSupport_diag u
  have hdiff : ((1 : ℂ) / (2 : ℕ)) * ∑ θ ∈ G.eigenvalueSupport u,
      (Complex.exp (Complex.I * (2 : ℕ) * (θ : ℂ) * (((q : ℝ) * Real.pi : ℝ) : ℂ)) - 1) *
        (G.spectralProj θ u u : ℂ) - (-1) =
      ((1 : ℂ) / 2) * ∑ θ ∈ G.eigenvalueSupport u,
        (Complex.exp (Complex.I * (2 : ℕ) * (θ : ℂ) * (((q : ℝ) * Real.pi : ℝ) : ℂ)) + 1) *
          (G.spectralProj θ u u : ℂ) := by
    have hsplit : ∑ θ ∈ G.eigenvalueSupport u,
        (Complex.exp (Complex.I * (2 : ℕ) * (θ : ℂ) * (((q : ℝ) * Real.pi : ℝ) : ℂ)) + 1) *
          (G.spectralProj θ u u : ℂ) =
        (∑ θ ∈ G.eigenvalueSupport u,
          (Complex.exp (Complex.I * (2 : ℕ) * (θ : ℂ) * (((q : ℝ) * Real.pi : ℝ) : ℂ)) - 1) *
            (G.spectralProj θ u u : ℂ)) +
        2 * ∑ θ ∈ G.eigenvalueSupport u, (G.spectralProj θ u u : ℂ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun θ _ ↦ ?_; ring
    rw [hsplit, hsum_diag]; norm_num; ring
  rw [hdiff, norm_mul, show ‖(1 : ℂ) / 2‖ = 1 / 2 by norm_num]
  have hexp_odd (k : ℤ) :
      Complex.exp (Complex.I * (((2 * (k : ℝ) + 1) * Real.pi : ℝ) : ℂ)) = -1 := by
    rw [show (((2 * (k : ℝ) + 1) * Real.pi : ℝ) : ℂ) =
        (k : ℂ) * (2 * Real.pi) + Real.pi by push_cast; ring,
      mul_add, Complex.exp_add, show Complex.I * ((k : ℂ) * (2 * (Real.pi : ℂ))) =
        (k : ℂ) * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, one_mul,
      show Complex.I * (Real.pi : ℂ) = Real.pi * Complex.I by ring, Complex.exp_pi_mul_I]
  have hterm_lt : ∀ θ ∈ G.eigenvalueSupport u,
      ‖(Complex.exp (Complex.I * (2 : ℕ) * (θ : ℂ) * (((q : ℝ) * Real.pi : ℝ) : ℂ)) + 1) *
        (G.spectralProj θ u u : ℂ)‖ ≤ ε * G.spectralProj θ u u := by
    intro θ hθ
    have hw_nn : 0 ≤ G.spectralProj θ u u := G.spectralProj_diag_nonneg θ u
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw_nn]
    refine mul_le_mul_of_nonneg_right ?_ hw_nn
    obtain ⟨i, hθi⟩ := hspan θ hθ
    have hpi_gt : 0 < Real.pi := Real.pi_pos
    have hδ_le : 2 * δ * Real.pi ≤ ε := by
      have hδ2 : δ ≤ ε / (2 * Real.pi) := min_le_right _ _
      have h1 : 2 * δ * Real.pi ≤ (ε / (2 * Real.pi)) * (2 * Real.pi) := by nlinarith
      rwa [div_mul_cancel₀ _ (by positivity)] at h1
    rcases hθi with rfl | rfl
    · have harg : Complex.I * (2 : ℕ) * (β i : ℂ) * (((q : ℝ) * Real.pi : ℝ) : ℂ) =
          Complex.I * ((2 * (q : ℝ) * β i * Real.pi : ℝ) : ℂ) := by push_cast; ring
      rw [harg, ← sub_neg_eq_add, ← hexp_odd (p i)]
      calc ‖Complex.exp (Complex.I * ((2 * (q : ℝ) * β i * Real.pi : ℝ) : ℂ)) -
              Complex.exp (Complex.I * (((2 * (p i : ℝ) + 1) * Real.pi : ℝ) : ℂ))‖
          ≤ |2 * (q : ℝ) * β i * Real.pi - (2 * (p i : ℝ) + 1) * Real.pi| :=
            norm_exp_I_mul_sub_exp_I_mul_le _ _
        _ = 2 * |(q : ℝ) * β i - (p i : ℝ) - 1 / 2| * Real.pi := by
            rw [show 2 * (q : ℝ) * β i * Real.pi - (2 * (p i : ℝ) + 1) * Real.pi =
              2 * ((q : ℝ) * β i - (p i : ℝ) - 1 / 2) * Real.pi by ring,
              abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hpi_gt]
        _ ≤ ε := by nlinarith [hp i]
    · have harg : Complex.I * (2 : ℕ) * ((-β i : ℝ) : ℂ) * (((q : ℝ) * Real.pi : ℝ) : ℂ) =
          Complex.I * ((-2 * (q : ℝ) * β i * Real.pi : ℝ) : ℂ) := by push_cast; ring
      rw [harg, ← sub_neg_eq_add, ← hexp_odd (-p i - 1)]
      calc ‖Complex.exp (Complex.I * ((-2 * (q : ℝ) * β i * Real.pi : ℝ) : ℂ)) -
              Complex.exp (Complex.I * (((2 * ((-p i - 1 : ℤ) : ℝ) + 1) * Real.pi : ℝ) : ℂ))‖
          ≤ |-2 * (q : ℝ) * β i * Real.pi - (2 * ((-p i - 1 : ℤ) : ℝ) + 1) * Real.pi| :=
            norm_exp_I_mul_sub_exp_I_mul_le _ _
        _ = 2 * |(q : ℝ) * β i - (p i : ℝ) - 1 / 2| * Real.pi := by
            push_cast
            rw [show -2 * (q : ℝ) * β i * Real.pi - (2 * (-(p i : ℝ) - 1) + 1) * Real.pi =
              -(2 * ((q : ℝ) * β i - (p i : ℝ) - 1 / 2) * Real.pi) by ring,
              abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_pos hpi_gt]
        _ ≤ ε := by nlinarith [hp i]
  have hsum_le : ‖∑ θ ∈ G.eigenvalueSupport u,
      (Complex.exp (Complex.I * (2 : ℕ) * (θ : ℂ) * (((q : ℝ) * Real.pi : ℝ) : ℂ)) + 1) *
        (G.spectralProj θ u u : ℂ)‖ ≤ ε := by
    calc _ ≤ ∑ θ ∈ G.eigenvalueSupport u,
          ‖(Complex.exp (Complex.I * (2 : ℕ) * (θ : ℂ) * (((q : ℝ) * Real.pi : ℝ) : ℂ)) + 1) *
            (G.spectralProj θ u u : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ θ ∈ G.eigenvalueSupport u, ε * G.spectralProj θ u u := Finset.sum_le_sum hterm_lt
      _ = ε * ∑ θ ∈ G.eigenvalueSupport u, G.spectralProj θ u u := (Finset.mul_sum _ _ _).symm
      _ = ε := by rw [G.sum_spectralProj_eigenvalueSupport_diag u, mul_one]
  norm_num at hsum_le ⊢; linarith

/-- If `0 ∈ G.eigenvalueSupport u`, then `(0, u)` and `(1, u)` are not strongly cospectral in
`blowUp 2 G`, so `blowUp 2 G` has no PGST between `(0, u)` and `(1, u)`. -/
theorem not_hasPrettyGoodStateTransfer_blowUp_two_of_zero_mem_support
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u : V} (h0 : (0 : ℝ) ∈ G.eigenvalueSupport u) :
    ¬ (blowUp 2 G).HasPrettyGoodStateTransfer (0, u) (1, u) := by
  intro hpgst
  have hsc := hpgst.areStronglyCospectral
  have hp0 : (blowUp 2 G).spectralProj 0 =
      1 - ((1 : ℝ) / 2) • (allOnesZMod 2 ℝ ⊗ₖ (1 - G.spectralProj 0)) :=
    spectralProj_blowUp_zero G
  have h01 : ((0 : ZMod 2), u) ≠ (1, u) := fun h ↦ by cases h
  rcases ((blowUp 2 G).areStronglyCospectral_def (0, u) (1, u)).mp hsc 0 with heq | hneg
  · have hval := congrFun heq (0, u)
    simp only [Matrix.mulVec_single_one, Matrix.col_apply, hp0, Matrix.sub_apply,
      Matrix.one_apply_eq, Matrix.one_apply_ne h01, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      allOnesZMod_apply, one_mul, smul_eq_mul] at hval; linarith
  · have hval := congrFun hneg (0, u)
    simp only [Pi.neg_apply, Matrix.mulVec_single_one, Matrix.col_apply, hp0, Matrix.sub_apply,
      Matrix.one_apply_eq, Matrix.one_apply_ne h01, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      allOnesZMod_apply, one_mul, smul_eq_mul] at hval
    have hdiag0 : G.spectralProj 0 u u = 0 := by linarith
    exact (G.mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero u 0).mp h0 hdiag0

/-- Necessity criterion (Theorem 3(4)): if `∑ m_i θ_i = 0` for `θ_i ∈ G.eigenvalueSupport u`
with `Odd (∑ m_i)`, then `blowUp 2 G` has no PGST between `(0, u)` and `(1, u)`. -/
theorem not_hasPrettyGoodStateTransfer_blowUp_two_of_odd_int_relation
    {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V)
    (θ : ι → ℝ) (m : ι → ℤ)
    (hsupp : ∀ i : ι, θ i ∈ G.eigenvalueSupport u)
    (hrel : ∑ i : ι, (m i : ℝ) * θ i = 0)
    (hodd : Odd (∑ i : ι, m i)) :
    ¬ (blowUp 2 G).HasPrettyGoodStateTransfer (0, u) (1, u) := by
  intro hpgst_ex
  by_cases h0 : (0 : ℝ) ∈ G.eigenvalueSupport u
  · exact not_hasPrettyGoodStateTransfer_blowUp_two_of_zero_mem_support G h0 hpgst_ex
  obtain ⟨γ, τ, hpgst⟩ := ((blowUp 2 G).hasPrettyGoodStateTransfer_def (0, u) (1, u)).mp hpgst_ex
  have hneg0 : (blowUp 2 G).spectralProj 0 (0, u) (1, u) =
      -(blowUp 2 G).spectralProj 0 (0, u) (0, u) := by
    have hp0 : (blowUp 2 G).spectralProj 0 =
        1 - ((1 : ℝ) / 2) • (allOnesZMod 2 ℝ ⊗ₖ (1 - G.spectralProj 0)) :=
      spectralProj_blowUp_zero G
    have h01 : ((0 : ZMod 2), u) ≠ (1, u) := fun h ↦ by cases h
    have hdiag : G.spectralProj 0 u u = 0 :=
      not_not.mp ((G.mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero u 0).not.mp h0)
    simp only [hp0, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne h01,
      Matrix.smul_apply, Matrix.kroneckerMap_apply, allOnesZMod_apply, one_mul, smul_eq_mul,
      hdiag]; norm_num
  have hmem0 : (0 : ℝ) ∈ (blowUp 2 G).eigenvalueSupport (0, u) := by
    rw [eigenvalueSupport_blowUp (le_rfl : 2 ≤ 2) G 0 u]; exact Finset.mem_insert_self 0 _
  have hlim0 := hpgst.tendsto_exp_of_spectralProj_apply_eq_neg hmem0 hneg0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hlim0
  have hγ : γ = -1 := neg_eq_iff_eq_neg.mp (tendsto_nhds_unique tendsto_const_nhds hlim0).symm
  subst hγ
  have hlim_θ (i : ι) : Filter.Tendsto
      (fun k ↦ Complex.exp (Complex.I * (τ k : ℂ) * (((2 : ℕ) : ℝ) * θ i : ℂ)))
      Filter.atTop (𝓝 (-1)) := by
    have hθ0 : θ i ≠ 0 := fun h ↦ h0 (h ▸ hsupp i)
    have hmem2 : ((2 : ℕ) : ℝ) * θ i ∈ (blowUp 2 G).eigenvalueSupport (0, u) := by
      rw [eigenvalueSupport_blowUp (le_rfl : 2 ≤ 2) G 0 u]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hsupp i))
    have heq2 : (blowUp 2 G).spectralProj (((2 : ℕ) : ℝ) * θ i) (0, u) (1, u) =
        (blowUp 2 G).spectralProj (((2 : ℕ) : ℝ) * θ i) (0, u) (0, u) := by
      rw [spectralProj_blowUp_mul_of_ne_zero (n := 2) G hθ0]; simp
    simpa only [Complex.ofReal_mul, Complex.ofReal_natCast] using
      hpgst.tendsto_exp_of_spectralProj_apply_eq hmem2 heq2
  have hprod_tend (s : Finset ι) : Filter.Tendsto
      (fun k ↦ ∏ i ∈ s, (Complex.exp (Complex.I * (τ k : ℂ) * (((2 : ℕ) : ℝ) * θ i : ℂ))) ^ (m i))
      Filter.atTop (𝓝 (∏ i ∈ s, (-1 : ℂ) ^ (m i))) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact ((hlim_θ a).zpow₀ (m a) (Or.inl (by norm_num))).mul ih
  have hprod_one (k : ℕ) :
      ∏ i : ι, (Complex.exp (Complex.I * (τ k : ℂ) * (((2 : ℕ) : ℝ) * θ i : ℂ))) ^ (m i) = 1 := by
    simp_rw [← Complex.exp_int_mul]; rw [← Complex.exp_sum]
    have hexp0 : ∑ i : ι, (m i : ℂ) * (Complex.I * (τ k : ℂ) * (((2 : ℕ) : ℝ) * θ i : ℂ)) =
        (2 * Complex.I * (τ k : ℂ)) * ((∑ i : ι, (m i : ℝ) * θ i : ℝ) : ℂ) := by
      push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    rw [hexp0, hrel, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hprod_zpow (s : Finset ι) :
      ∏ i ∈ s, (-1 : ℂ) ^ (m i) = (-1 : ℂ) ^ (∑ i ∈ s, m i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  have hpow : (-1 : ℂ) ^ (∑ i : ι, m i) = 1 := by
    rw [← hprod_zpow Finset.univ]
    exact tendsto_nhds_unique (hprod_tend Finset.univ)
      (by simp_rw [hprod_one]; exact tendsto_const_nhds)
  rw [hodd.neg_one_zpow] at hpow; norm_num at hpow

private lemma norm_exp_I_mul_two_add_one_le {t0 θ ε : ℝ} {p : ℤ}
    (h : 2 * |t0 * θ - (p : ℝ) - 1 / 2| * Real.pi ≤ ε) :
    ‖Complex.exp (Complex.I * (2 : ℕ) * (θ : ℂ) * ((t0 * Real.pi : ℝ) : ℂ)) + 1‖ ≤ ε := by
  have hexp_odd (k : ℤ) :
      Complex.exp (Complex.I * (((2 * (k : ℝ) + 1) * Real.pi : ℝ) : ℂ)) = -1 := by
    rw [show (((2 * (k : ℝ) + 1) * Real.pi : ℝ) : ℂ) =
        (k : ℂ) * (2 * Real.pi) + Real.pi by push_cast; ring,
      mul_add, Complex.exp_add, show Complex.I * ((k : ℂ) * (2 * (Real.pi : ℂ))) =
        (k : ℂ) * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, one_mul,
      show Complex.I * (Real.pi : ℂ) = Real.pi * Complex.I by ring, Complex.exp_pi_mul_I]
  have harg : Complex.I * (2 : ℕ) * (θ : ℂ) * ((t0 * Real.pi : ℝ) : ℂ) =
      Complex.I * ((2 * t0 * θ * Real.pi : ℝ) : ℂ) := by push_cast; ring
  rw [harg, ← sub_neg_eq_add, ← hexp_odd p]
  calc ‖Complex.exp (Complex.I * ((2 * t0 * θ * Real.pi : ℝ) : ℂ)) -
          Complex.exp (Complex.I * (((2 * (p : ℝ) + 1) * Real.pi : ℝ) : ℂ))‖
      ≤ |2 * t0 * θ * Real.pi - (2 * (p : ℝ) + 1) * Real.pi| :=
        norm_exp_I_mul_sub_exp_I_mul_le _ _
    _ = 2 * |t0 * θ - (p : ℝ) - 1 / 2| * Real.pi := by
        rw [show 2 * t0 * θ * Real.pi - (2 * (p : ℝ) + 1) * Real.pi =
          2 * (t0 * θ - (p : ℝ) - 1 / 2) * Real.pi by ring,
          abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
    _ ≤ ε := h

/-- Sufficient Kronecker criterion with one extra eigenvalue `θ₀ = 1 - ∑ a_i β_i`: if `{1} ∪ {β_i}`
is `ℚ`-linearly independent and `σ_u(G) ⊆ ±{β_i} ∪ {±θ₀}`, then `blowUp 2 G` admits PGST between
`(0, u)` and `(1, u)`. -/
theorem hasPGST_blowUp_two_of_pm_linearIndependent_add_rel
    {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V)
    (β : ι → ℝ) (hli : LinearIndependent ℚ (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) β))
    (θ₀ : ℝ) (a : ι → ℤ) (hrel : θ₀ = 1 - ∑ i : ι, (a i : ℝ) * β i)
    (hspan : ∀ θ ∈ G.eigenvalueSupport u,
      (∃ i : ι, θ = β i ∨ θ = -β i) ∨ θ = θ₀ ∨ θ = -θ₀) :
    (blowUp 2 G).HasPrettyGoodStateTransfer (0, u) (1, u) := by
  rw [SimpleGraph.hasPrettyGoodStateTransfer_iff_exists_phase_forall]
  have h01 : ((0 : ZMod 2), u) ≠ (1, u) := fun h ↦ by cases h
  refine ⟨h01, -1, by simp, fun ε hε ↦ ?_⟩
  let M : ℝ := 1 + ∑ i : ι, |(a i : ℝ)|
  have hM_ge : 1 ≤ M := by
    have hnn : 0 ≤ ∑ i : ι, |(a i : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp [M]; linarith
  have hM_pos : 0 < M := by linarith
  let δ : ℝ := min (1 / 4) (ε / (2 * Real.pi * M))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le : 2 * (M * δ) * Real.pi ≤ ε := by
    have hδ2 : δ ≤ ε / (2 * Real.pi * M) := min_le_right _ _
    have h1 : 2 * (M * δ) * Real.pi ≤ 2 * (M * (ε / (2 * Real.pi * M))) * Real.pi := by
      have hpi : 0 < Real.pi := Real.pi_pos
      gcongr
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hM_ne : M ≠ 0 := ne_of_gt hM_pos
    have h2 : 2 * (M * (ε / (2 * Real.pi * M))) * Real.pi = ε := by
      field_simp [hpi_ne, hM_ne]
    linarith
  let S : ℤ := ∑ i : ι, a i
  have happrox : ∃ (t0 : ℝ) (p : ι → ℤ) (p0 : ℤ),
      (∀ i : ι, |t0 * β i - (p i : ℝ) - 1 / 2| < δ) ∧
      |t0 * θ₀ - (p0 : ℝ) - 1 / 2| ≤ M * δ := by
    rcases Int.even_or_odd S with ⟨k, hk⟩ | ⟨k, hk⟩
    · obtain ⟨q, p, hp⟩ :=
        kronecker_approx_of_linearIndependent β (fun i ↦ (1 - β i) / 2) hli hδ
      refine ⟨(q : ℝ) + 1 / 2, p, q - (∑ i : ι, a i * p i) - k, fun i ↦ ?_, ?_⟩
      · have heq : ((q : ℝ) + 1 / 2) * β i - (p i : ℝ) - 1 / 2 =
            (q : ℝ) * β i - (p i : ℝ) - (1 - β i) / 2 := by ring
        rw [heq]; exact hp i
      · have hS : (∑ i : ι, (a i : ℝ)) = 2 * (k : ℝ) := by
          exact_mod_cast (by linarith : S = 2 * k)
        have hdiff : ((q : ℝ) + 1 / 2) * θ₀ - ((q - (∑ i : ι, a i * p i) - k : ℤ) : ℝ) - 1 / 2 =
            - ∑ i : ι, (a i : ℝ) * (((q : ℝ) + 1 / 2) * β i - (p i : ℝ) - 1 / 2) := by
          rw [hrel]; push_cast
          simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, hS]
          ring
        calc |((q : ℝ) + 1 / 2) * θ₀ - ((q - (∑ i : ι, a i * p i) - k : ℤ) : ℝ) - 1 / 2|
            = |∑ i : ι, (a i : ℝ) * (((q : ℝ) + 1 / 2) * β i - (p i : ℝ) - 1 / 2)| := by
              rw [hdiff, abs_neg]
          _ ≤ ∑ i : ι, |(a i : ℝ) * (((q : ℝ) + 1 / 2) * β i - (p i : ℝ) - 1 / 2)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : ι, |(a i : ℝ)| * δ := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [abs_mul]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              have heq : ((q : ℝ) + 1 / 2) * β i - (p i : ℝ) - 1 / 2 =
                  (q : ℝ) * β i - (p i : ℝ) - (1 - β i) / 2 := by ring
              rw [heq]; exact le_of_lt (hp i)
          _ = (∑ i : ι, |(a i : ℝ)|) * δ := (Finset.sum_mul _ _ _).symm
          _ ≤ M * δ := by dsimp [M]; nlinarith
    · obtain ⟨q, p, hp⟩ := kronecker_approx_of_linearIndependent β (fun _ ↦ 1 / 2) hli hδ
      refine ⟨(q : ℝ), p, q - (∑ i : ι, a i * p i) - (k + 1), hp, ?_⟩
      have hS : (∑ i : ι, (a i : ℝ)) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
      have hdiff : (q : ℝ) * θ₀ - ((q - (∑ i : ι, a i * p i) - (k + 1) : ℤ) : ℝ) - 1 / 2 =
          - ∑ i : ι, (a i : ℝ) * ((q : ℝ) * β i - (p i : ℝ) - 1 / 2) := by
        rw [hrel]; push_cast
        simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, hS]
        ring
      calc |(q : ℝ) * θ₀ - ((q - (∑ i : ι, a i * p i) - (k + 1) : ℤ) : ℝ) - 1 / 2|
          = |∑ i : ι, (a i : ℝ) * ((q : ℝ) * β i - (p i : ℝ) - 1 / 2)| := by
            rw [hdiff, abs_neg]
        _ ≤ ∑ i : ι, |(a i : ℝ) * ((q : ℝ) * β i - (p i : ℝ) - 1 / 2)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : ι, |(a i : ℝ)| * δ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (le_of_lt (hp i)) (abs_nonneg _)
        _ = (∑ i : ι, |(a i : ℝ)|) * δ := (Finset.sum_mul _ _ _).symm
        _ ≤ M * δ := by dsimp [M]; nlinarith
  obtain ⟨t0, p, p0, hp, hp0⟩ := happrox
  refine ⟨t0 * Real.pi, ?_⟩
  rw [quantumWalk_blowUp_apply_of_ne (le_rfl : 2 ≤ 2) G (t0 * Real.pi)
    (by decide : (0 : ZMod 2) ≠ 1) u]
  have hsum_diag : ∑ θ ∈ G.eigenvalueSupport u, (G.spectralProj θ u u : ℂ) = 1 := by
    exact_mod_cast G.sum_spectralProj_eigenvalueSupport_diag u
  have hdiff : ((1 : ℂ) / (2 : ℕ)) * ∑ θ ∈ G.eigenvalueSupport u,
      (Complex.exp (Complex.I * (2 : ℕ) * (θ : ℂ) * ((t0 * Real.pi : ℝ) : ℂ)) - 1) *
        (G.spectralProj θ u u : ℂ) - (-1) =
      ((1 : ℂ) / 2) * ∑ θ ∈ G.eigenvalueSupport u,
        (Complex.exp (Complex.I * (2 : ℕ) * (θ : ℂ) * ((t0 * Real.pi : ℝ) : ℂ)) + 1) *
          (G.spectralProj θ u u : ℂ) := by
    have hsplit : ∑ θ ∈ G.eigenvalueSupport u,
        (Complex.exp (Complex.I * (2 : ℕ) * (θ : ℂ) * ((t0 * Real.pi : ℝ) : ℂ)) + 1) *
          (G.spectralProj θ u u : ℂ) =
        (∑ θ ∈ G.eigenvalueSupport u,
          (Complex.exp (Complex.I * (2 : ℕ) * (θ : ℂ) * ((t0 * Real.pi : ℝ) : ℂ)) - 1) *
            (G.spectralProj θ u u : ℂ)) +
        2 * ∑ θ ∈ G.eigenvalueSupport u, (G.spectralProj θ u u : ℂ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun θ _ ↦ ?_; ring
    rw [hsplit, hsum_diag]; norm_num; ring
  rw [hdiff, norm_mul, show ‖(1 : ℂ) / 2‖ = 1 / 2 by norm_num]
  have hterm_lt : ∀ θ ∈ G.eigenvalueSupport u,
      ‖(Complex.exp (Complex.I * (2 : ℕ) * (θ : ℂ) * ((t0 * Real.pi : ℝ) : ℂ)) + 1) *
        (G.spectralProj θ u u : ℂ)‖ ≤ ε * G.spectralProj θ u u := by
    intro θ hθ
    have hw_nn : 0 ≤ G.spectralProj θ u u := G.spectralProj_diag_nonneg θ u
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw_nn]
    refine mul_le_mul_of_nonneg_right ?_ hw_nn
    rcases hspan θ hθ with ⟨i, rfl | rfl⟩ | rfl | rfl
    · refine norm_exp_I_mul_two_add_one_le (p := p i) ?_
      have hi := le_of_lt (hp i)
      have h1 : |t0 * β i - (p i : ℝ) - 1 / 2| ≤ M * δ := hi.trans (by nlinarith)
      nlinarith [Real.pi_pos]
    · refine norm_exp_I_mul_two_add_one_le (p := -p i - 1) ?_
      have heq : |t0 * (-β i) - ((-p i - 1 : ℤ) : ℝ) - 1 / 2| =
          |t0 * β i - (p i : ℝ) - 1 / 2| := by
        push_cast
        rw [show t0 * (-β i) - (-(p i : ℝ) - 1) - 1 / 2 = -(t0 * β i - (p i : ℝ) - 1 / 2) by
          ring, abs_neg]
      rw [heq]
      have hi := le_of_lt (hp i)
      have h1 : |t0 * β i - (p i : ℝ) - 1 / 2| ≤ M * δ := hi.trans (by nlinarith)
      nlinarith [Real.pi_pos]
    · refine norm_exp_I_mul_two_add_one_le (p := p0) ?_
      nlinarith [Real.pi_pos]
    · refine norm_exp_I_mul_two_add_one_le (p := -p0 - 1) ?_
      have heq : |t0 * (-θ₀) - ((-p0 - 1 : ℤ) : ℝ) - 1 / 2| =
          |t0 * θ₀ - (p0 : ℝ) - 1 / 2| := by
        push_cast
        rw [show t0 * (-θ₀) - (-(p0 : ℝ) - 1) - 1 / 2 = -(t0 * θ₀ - (p0 : ℝ) - 1 / 2) by
          ring, abs_neg]
      rw [heq]; nlinarith [Real.pi_pos]
  have hsum_le : ‖∑ θ ∈ G.eigenvalueSupport u,
      (Complex.exp (Complex.I * (2 : ℕ) * (θ : ℂ) * ((t0 * Real.pi : ℝ) : ℂ)) + 1) *
        (G.spectralProj θ u u : ℂ)‖ ≤ ε := by
    calc _ ≤ ∑ θ ∈ G.eigenvalueSupport u,
          ‖(Complex.exp (Complex.I * (2 : ℕ) * (θ : ℂ) * ((t0 * Real.pi : ℝ) : ℂ)) + 1) *
            (G.spectralProj θ u u : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ θ ∈ G.eigenvalueSupport u, ε * G.spectralProj θ u u := Finset.sum_le_sum hterm_lt
      _ = ε * ∑ θ ∈ G.eigenvalueSupport u, G.spectralProj θ u u := (Finset.mul_sum _ _ _).symm
      _ = ε := by rw [G.sum_spectralProj_eigenvalueSupport_diag u, mul_one]
  norm_num at hsum_le ⊢; linarith

end BlowUpPGSTCriteria

end Papers.arxiv_2308_13887
