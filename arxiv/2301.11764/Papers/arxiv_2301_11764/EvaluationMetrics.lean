module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Cifuentes, Jan Draisma, Oskar
   Henriksson, Annachiara Korchmaros, Kaie Kubjas, "3D genome reconstruction from partially
   phased Hi-C data", arXiv:2301.11764 (v2), https://arxiv.org/abs/2301.11764v2, DOI:
   https://doi.org/10.1007/s11538-024-01263-7. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11764.DistanceGeometry

import Mathlib.Analysis.Normed.Affine.MazurUlam

/-!
# Evaluation Metrics and Patski Contact Preprocessing

This module formalizes the experimental reconstruction quality metrics (multiplicative noise
perturbation, Procrustes minimal root-mean-square distance, and single-chromosome bipartite index)
and the Patski X-chromosome contact preprocessing and haplotype-reassignment formulas from
Cifuentes, Draisma, Henriksson, Korchmaros, and Kubjas, *3D genome reconstruction from partially
phased Hi-C data* (`arXiv:2301.11764v2`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_11764.procrustesRmsdObj`, `Papers.arxiv_2301_11764.procrustesRmsd`,
  `Papers.arxiv_2301_11764.procrustesRmsd_eq_zero_of_scaled_isometryEquiv`: minimal Procrustes
  root-mean-square distance modulo orthogonal transformations, positive scaling, and translations.
* `Papers.arxiv_2301_11764.bipartiteIntraContact`,
  `Papers.arxiv_2301_11764.bipartiteInterContact`, `Papers.arxiv_2301_11764.bipartiteIndex`:
  bipartite index `BI(h)` and its rigid-motion and positive-scaling invariance.
* `Papers.arxiv_2301_11764.totalContactCount`, `Papers.arxiv_2301_11764.unambiguityQuotient`,
  `Papers.arxiv_2301_11764.reassignedCU`, `Papers.arxiv_2301_11764.reassignedCP`,
  `Papers.arxiv_2301_11764.reassignedCA`: locus total contact count `T(i)`, unambiguity quotient
  `UQ(i) ∈ [0, 1]`, and contact reassignment with exact conservation of locus-pair contacts across
  all three regimes `(U, U)`, `(U, A)`, and `(A, A)`.

## Source correspondence

* Section 5.1: multiplicative noise model and Procrustes RMSD.
* Section 5.2: bipartite index `BI(h)`.
* Appendix: `T(i)`, `UQ(i)`, and Patski contact reassignment formulas.

## Formalization Notes

None. Distinct-bead (`i ≠ j`) guards on inverse squared distances and nonzero-denominator hypotheses
on contact reassignment ratios are stated explicitly.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2301_11764

/-! ### §5.1 Multiplicative noise perturbation and Procrustes RMSD quality metric -/

/-- Multiplicative noise perturbation `(1 + δ) * c` applied entrywise to a contact count `c` for
relative perturbation `δ ∈ (-ε, ε)`. -/
def multiplicativeNoisyContact (c δ : ℝ) : ℝ := (1 + δ) * c

/-- Definitional unfolding of `multiplicativeNoisyContact`. -/
theorem multiplicativeNoisyContact_def (c δ : ℝ) :
    multiplicativeNoisyContact c δ = (1 + δ) * c := by rfl

/-- Relative error bound `|(1 + δ) c - c| ≤ ε |c|` whenever `|δ| ≤ ε`. -/
theorem abs_multiplicativeNoisyContact_sub_le {c δ ε : ℝ} (hδ : |δ| ≤ ε) :
    |multiplicativeNoisyContact c δ - c| ≤ ε * |c| := by
  have hsub : multiplicativeNoisyContact c δ - c = δ * c := by
    simp [multiplicativeNoisyContact]; ring
  rw [hsub, abs_mul]
  exact mul_le_mul_of_nonneg_right hδ (abs_nonneg c)

/-- Objective value inside the Procrustes root-mean-square distance for `R ∈ O(3)`, `s > 0`, and
`b ∈ ℝ³`. -/
noncomputable def procrustesRmsdObj {n : ℕ}
    (xStar yStar x y : Fin n → EuclideanSpace ℝ (Fin 3))
    (R : Matrix.orthogonalGroup (Fin 3) ℝ) (s : ℝ) (b : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt (((2 * n : ℝ))⁻¹ * ∑ i : Fin n,
    (‖(s • orthogonalAction R (x i) + b) - xStar i‖ ^ 2 +
      ‖(s • orthogonalAction R (y i) + b) - yStar i‖ ^ 2))

/-- Minimal root-mean-square distance (Procrustes RMSD) between `(xStar, yStar)` and `(x, y)` over
`R ∈ O(3)`, `s > 0`, and `b ∈ ℝ³`. -/
noncomputable def procrustesRmsd {n : ℕ}
    (xStar yStar x y : Fin n → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  sInf {v : ℝ | ∃ (R : Matrix.orthogonalGroup (Fin 3) ℝ) (s : ℝ)
    (b : EuclideanSpace ℝ (Fin 3)), 0 < s ∧ v = procrustesRmsdObj xStar yStar x y R s b}

/-- Definitional unfolding of `procrustesRmsd`. -/
theorem procrustesRmsd_def {n : ℕ} (xStar yStar x y : Fin n → EuclideanSpace ℝ (Fin 3)) :
    procrustesRmsd xStar yStar x y =
      sInf {v : ℝ | ∃ (R : Matrix.orthogonalGroup (Fin 3) ℝ) (s : ℝ)
        (b : EuclideanSpace ℝ (Fin 3)), 0 < s ∧
          v = procrustesRmsdObj xStar yStar x y R s b} := by rfl

/-- Nonnegativity of `procrustesRmsdObj`. -/
theorem procrustesRmsdObj_nonneg {n : ℕ} (xStar yStar x y : Fin n → EuclideanSpace ℝ (Fin 3))
    (R : Matrix.orthogonalGroup (Fin 3) ℝ) (s : ℝ) (b : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ procrustesRmsdObj xStar yStar x y R s b := Real.sqrt_nonneg _

/-- Nonnegativity of `procrustesRmsd`. -/
theorem procrustesRmsd_nonneg {n : ℕ} (xStar yStar x y : Fin n → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ procrustesRmsd xStar yStar x y := by
  apply Real.sInf_nonneg; rintro v ⟨R, s, b, _, rfl⟩
  exact procrustesRmsdObj_nonneg xStar yStar x y R s b

/-- Upper bound on `procrustesRmsd` by any choice of `R ∈ O(3)`, `s > 0`, and `b ∈ ℝ³`. -/
theorem procrustesRmsd_le_obj {n : ℕ} (xStar yStar x y : Fin n → EuclideanSpace ℝ (Fin 3))
    (R : Matrix.orthogonalGroup (Fin 3) ℝ) {s : ℝ} (hs : 0 < s) (b : EuclideanSpace ℝ (Fin 3)) :
    procrustesRmsd xStar yStar x y ≤ procrustesRmsdObj xStar yStar x y R s b := by
  refine csInf_le ⟨0, ?_⟩ ⟨R, s, b, hs, rfl⟩
  rintro v ⟨R', s', b', _, rfl⟩; exact procrustesRmsdObj_nonneg xStar yStar x y R' s' b'

@[simp, grind =] theorem procrustesRmsd_self {n : ℕ} (x y : Fin n → EuclideanSpace ℝ (Fin 3)) :
    procrustesRmsd x y x y = 0 :=
  le_antisymm ((procrustesRmsd_le_obj x y x y 1 zero_lt_one 0).trans_eq
    (by simp [procrustesRmsdObj])) (procrustesRmsd_nonneg x y x y)

/-- Procrustes RMSD vanishes whenever `(x, y)` is a positively scaled rigid-motion image of
`(xStar, yStar)`. -/
theorem procrustesRmsd_eq_zero_of_scaled_isometryEquiv {n : ℕ}
    (xStar yStar x y : Fin n → EuclideanSpace ℝ (Fin 3))
    (g : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)) {s : ℝ} (hs : 0 < s)
    (hx : ∀ i : Fin n, x i = s • g (xStar i)) (hy : ∀ i : Fin n, y i = s • g (yStar i)) :
    procrustesRmsd xStar yStar x y = 0 := by
  let L := g.symm.toRealLinearIsometryEquiv
  let b₃ := EuclideanSpace.basisFun (Fin 3) ℝ
  let R : Matrix.orthogonalGroup (Fin 3) ℝ :=
    ⟨L.toLinearEquiv.toLinearMap.toMatrix b₃.toBasis b₃.toBasis, L.toMatrix_mem_unitaryGroup b₃ b₃⟩
  have hRL : ∀ u : EuclideanSpace ℝ (Fin 3), orthogonalAction R u = L u := fun u ↦ by
    rw [orthogonalAction_def]
    apply WithLp.ofLp_injective 2
    have hmul := LinearMap.toMatrix_mulVec_repr b₃.toBasis b₃.toBasis L.toLinearEquiv.toLinearMap u
    have hrepr : ∀ v : EuclideanSpace ℝ (Fin 3), (b₃.toBasis.repr v : Fin 3 → ℝ) = v.ofLp :=
      fun v ↦ funext fun c ↦ by simp [b₃, EuclideanSpace.basisFun_toBasis, PiLp.basisFun_repr]
    simpa [R, hrepr] using hmul
  have halign : ∀ u : EuclideanSpace ℝ (Fin 3),
      s⁻¹ • orthogonalAction R (s • g u) + g.symm 0 = u := fun u ↦ by
    rw [← orthogonalLinearIsometryEquiv_apply, map_smul, orthogonalLinearIsometryEquiv_apply,
      smul_smul, inv_mul_cancel₀ hs.ne', one_smul, hRL (g u)]
    change g.symm.toRealLinearIsometryEquiv (g u) + g.symm 0 = u
    rw [IsometryEquiv.toRealLinearIsometryEquiv_apply, g.symm_apply_apply, sub_add_cancel]
  refine le_antisymm ?_ (procrustesRmsd_nonneg xStar yStar x y)
  exact (procrustesRmsd_le_obj xStar yStar x y R (inv_pos.mpr hs) (g.symm 0)).trans_eq
    (by simp [procrustesRmsdObj, hx, hy, halign])

/-! ### §5.2 Bipartite index -/

/-- Numerator of the single-chromosome bipartite index `BI(h)`, summing inverse squared distances
over distinct bead pairs within `{0, …, h - 1}` and within `{h, …, n - 1}`. -/
noncomputable def bipartiteIntraContact {n : ℕ}
    (z : Fin n → EuclideanSpace ℝ (Fin 3)) (h : ℕ) : ℝ :=
  ((h : ℝ) ^ 2)⁻¹ *
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < h),
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < h ∧ i ≠ j), (‖z i - z j‖ ^ 2)⁻¹) +
    (((n - h : ℕ) : ℝ) ^ 2)⁻¹ *
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ h ≤ i.1),
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ h ≤ j.1 ∧ i ≠ j), (‖z i - z j‖ ^ 2)⁻¹)

/-- Denominator of the single-chromosome bipartite index `BI(h)` across hinge index `h`. -/
noncomputable def bipartiteInterContact {n : ℕ}
    (z : Fin n → EuclideanSpace ℝ (Fin 3)) (h : ℕ) : ℝ :=
  (2 / ((h : ℝ) * ((n - h : ℕ) : ℝ))) *
    (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < h),
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ h ≤ j.1), (‖z i - z j‖ ^ 2)⁻¹)

/-- Single-chromosome bipartite index `BI(h)` measuring the ratio of intra-superdomain to
inter-superdomain contacts across boundary locus `h`. -/
noncomputable def bipartiteIndex {n : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin 3)) (h : ℕ) : ℝ :=
  bipartiteIntraContact z h / bipartiteInterContact z h

/-- Definitional unfolding of `bipartiteIndex`. -/
theorem bipartiteIndex_def {n : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin 3)) (h : ℕ) :
    bipartiteIndex z h = bipartiteIntraContact z h / bipartiteInterContact z h := by rfl

/-- Nonnegativity of `bipartiteIndex`. -/
theorem bipartiteIndex_nonneg {n : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin 3)) (h : ℕ) :
    0 ≤ bipartiteIndex z h := by
  unfold bipartiteIndex bipartiteIntraContact bipartiteInterContact; positivity

/-- Strict positivity of `bipartiteInterContact` for distinct bead coordinates and `0 < h < n`. -/
theorem bipartiteInterContact_pos {n : ℕ} {z : Fin n → EuclideanSpace ℝ (Fin 3)}
    (hinj : Function.Injective z) {h : ℕ} (hh₀ : 0 < h) (hhn : h < n) :
    0 < bipartiteInterContact z h := by
  unfold bipartiteInterContact
  have h1 : (0 : ℝ) < h := Nat.cast_pos.mpr hh₀
  have h2 : (0 : ℝ) < ((n - h : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  refine mul_pos (by positivity) ?_
  let i₀ : Fin n := ⟨0, by omega⟩
  let j₀ : Fin n := ⟨h, hhn⟩
  have hne : z i₀ - z j₀ ≠ 0 := sub_ne_zero.mpr (hinj.ne (by simp [i₀, j₀, Fin.ext_iff]; omega))
  have hterm : 0 < (‖z i₀ - z j₀‖ ^ 2)⁻¹ := by positivity
  have hinner : (‖z i₀ - z j₀‖ ^ 2)⁻¹ ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ h ≤ j.1), (‖z i₀ - z j‖ ^ 2)⁻¹ :=
    Finset.single_le_sum (f := fun j : Fin n ↦ (‖z i₀ - z j‖ ^ 2)⁻¹)
      (fun _ _ ↦ by positivity) (by simp [j₀])
  have houter : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ h ≤ j.1), (‖z i₀ - z j‖ ^ 2)⁻¹) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < h),
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ h ≤ j.1), (‖z i - z j‖ ^ 2)⁻¹ :=
    Finset.single_le_sum
      (f := fun i : Fin n ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ h ≤ j.1),
        (‖z i - z j‖ ^ 2)⁻¹)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (by simp [i₀, hh₀])
  linarith

@[simp, grind =] theorem bipartiteIndex_comp_isometryEquiv {n : ℕ}
    (z : Fin n → EuclideanSpace ℝ (Fin 3))
    (g : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)) (h : ℕ) :
    bipartiteIndex (g ∘ z) h = bipartiteIndex z h := by
  have hnorm : ∀ i j : Fin n, ‖g (z i) - g (z j)‖ = ‖z i - z j‖ := fun i j ↦ by
    simp only [← dist_eq_norm, g.dist_eq]
  simp only [bipartiteIndex, bipartiteIntraContact, bipartiteInterContact,
    Function.comp_apply, hnorm]

/-- Positive-scaling invariance of `bipartiteIndex`. -/
@[simp] theorem bipartiteIndex_smul {n : ℕ} {s : ℝ} (hs : 0 < s)
    (z : Fin n → EuclideanSpace ℝ (Fin 3)) (h : ℕ) :
    bipartiteIndex (fun i ↦ s • z i) h = bipartiteIndex z h := by
  have hinv : ∀ i j : Fin n,
      (‖s • z i - s • z j‖ ^ 2)⁻¹ = (s ^ 2)⁻¹ * (‖z i - z j‖ ^ 2)⁻¹ := fun i j ↦ by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs.le, mul_pow, mul_inv]
  have hIntra : bipartiteIntraContact (fun i ↦ s • z i) h =
      (s ^ 2)⁻¹ * bipartiteIntraContact z h := by
    simp only [bipartiteIntraContact, hinv, ← Finset.mul_sum]; ring
  have hInter : bipartiteInterContact (fun i ↦ s • z i) h =
      (s ^ 2)⁻¹ * bipartiteInterContact z h := by
    simp only [bipartiteInterContact, hinv, ← Finset.mul_sum]; ring
  rw [bipartiteIndex, hIntra, hInter,
    mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero 2 hs.ne')), ← bipartiteIndex]

/-! ### Appendix: Locus total contact count, unambiguity quotient, and contact reassignment -/

/-- Total contact count `T(i)` of locus `i : Fin n` across raw contact matrices. -/
def totalContactCount {n : ℕ} (CA : Matrix (Fin n) (Fin n) ℝ)
    (CP : Matrix (Fin (2 * n)) (Fin n) ℝ) (CU : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (i : Fin n) : ℝ :=
  (∑ j : Fin n, (CA i j + CP (firstHomologIndex i) j + CP (secondHomologIndex i) j)) +
    (∑ k : Fin (2 * n), (CP k i + CU (firstHomologIndex i) k + CU (secondHomologIndex i) k))

/-- Definitional unfolding of `totalContactCount`. -/
theorem totalContactCount_def {n : ℕ} (CA : Matrix (Fin n) (Fin n) ℝ)
    (CP : Matrix (Fin (2 * n)) (Fin n) ℝ) (CU : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (i : Fin n) :
    totalContactCount CA CP CU i =
      (∑ j : Fin n, (CA i j + CP (firstHomologIndex i) j + CP (secondHomologIndex i) j)) +
        (∑ k : Fin (2 * n),
          (CP k i + CU (firstHomologIndex i) k + CU (secondHomologIndex i) k)) := by rfl

/-- Sum of contacts involving locus `i` in which homologs `x_i` and `y_i` are distinguished. -/
def distinguishableContactCount {n : ℕ} (CP : Matrix (Fin (2 * n)) (Fin n) ℝ)
    (CU : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (i : Fin n) : ℝ :=
  (∑ j : Fin n, (CP (firstHomologIndex i) j + CP (secondHomologIndex i) j)) +
    (∑ k : Fin (2 * n), (CU (firstHomologIndex i) k + CU (secondHomologIndex i) k))

/-- Unambiguity quotient `UQ(i)` measuring the fraction of total contacts `T(i)` at locus `i` in
which `x_i` and `y_i` are distinguished. -/
noncomputable def unambiguityQuotient {n : ℕ} (CA : Matrix (Fin n) (Fin n) ℝ)
    (CP : Matrix (Fin (2 * n)) (Fin n) ℝ) (CU : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (i : Fin n) : ℝ :=
  distinguishableContactCount CP CU i / totalContactCount CA CP CU i

/-- Definitional unfolding of `unambiguityQuotient`. -/
theorem unambiguityQuotient_def {n : ℕ} (CA : Matrix (Fin n) (Fin n) ℝ)
    (CP : Matrix (Fin (2 * n)) (Fin n) ℝ) (CU : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (i : Fin n) :
    unambiguityQuotient CA CP CU i =
      distinguishableContactCount CP CU i / totalContactCount CA CP CU i := by rfl

/-- For nonnegative contact matrices with `T(i) > 0`, `UQ(i)` lies in `[0, 1]`. -/
theorem unambiguityQuotient_mem_Icc {n : ℕ} {CA : Matrix (Fin n) (Fin n) ℝ}
    {CP : Matrix (Fin (2 * n)) (Fin n) ℝ} {CU : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hCA : ∀ i j, 0 ≤ CA i j) (hCP : ∀ k j, 0 ≤ CP k j) (hCU : ∀ a b, 0 ≤ CU a b)
    {i : Fin n} (hTi : 0 < totalContactCount CA CP CU i) :
    0 ≤ unambiguityQuotient CA CP CU i ∧ unambiguityQuotient CA CP CU i ≤ 1 := by
  have hnum_nonneg : 0 ≤ distinguishableContactCount CP CU i :=
    add_nonneg (Finset.sum_nonneg fun j _ ↦ add_nonneg (hCP _ j) (hCP _ j))
      (Finset.sum_nonneg fun k _ ↦ add_nonneg (hCU _ k) (hCU _ k))
  have hdiff : totalContactCount CA CP CU i - distinguishableContactCount CP CU i =
      (∑ j : Fin n, CA i j) + (∑ k : Fin (2 * n), CP k i) := by
    simp only [totalContactCount, distinguishableContactCount, Finset.sum_add_distrib]; ring
  have hA_nn : 0 ≤ ∑ j : Fin n, CA i j := Finset.sum_nonneg fun j _ ↦ hCA i j
  have hP_nn : 0 ≤ ∑ k : Fin (2 * n), CP k i := Finset.sum_nonneg fun k _ ↦ hCP k i
  exact ⟨div_nonneg hnum_nonneg hTi.le, (div_le_one hTi).mpr (by linarith)⟩

/-- Total raw contacts across all nine haplotype-resolved, partially resolved, and unphased
channels between genomic loci `i` and `j`. -/
def rawLocusPairContactSum {n : ℕ}
    (rawCU : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (rawCP : Matrix (Fin (2 * n)) (Fin n) ℝ)
    (rawCA : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  rawCU (firstHomologIndex i) (firstHomologIndex j) +
    rawCU (firstHomologIndex i) (secondHomologIndex j) +
    rawCU (secondHomologIndex i) (firstHomologIndex j) +
    rawCU (secondHomologIndex i) (secondHomologIndex j) +
    rawCP (firstHomologIndex i) j + rawCP (secondHomologIndex i) j +
    rawCP (firstHomologIndex j) i + rawCP (secondHomologIndex j) i + rawCA i j

/-- Reassigned unambiguous `2n × 2n` contact matrix `C^U` supported on `i, j ∈ U`. -/
noncomputable def reassignedCU {n : ℕ} (U : Finset (Fin n))
    (rawCU : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (rawCP : Matrix (Fin (2 * n)) (Fin n) ℝ)
    (rawCA : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.of fun a b ↦
    let i := beadLocus a; let j := beadLocus b
    if i ∈ U ∧ j ∈ U then
      rawCU a b +
        rawCP a j * (rawCU a b / (rawCU a (firstHomologIndex j) + rawCU a (secondHomologIndex j))) +
        rawCP b i * (rawCU a b / (rawCU (firstHomologIndex i) b + rawCU (secondHomologIndex i) b)) +
        rawCA i j * (rawCU a b / ambiguousCountMatrix rawCU i j)
    else 0

/-- Reassigned partially ambiguous `2n × n` contact matrix `C^P` supported on `i ∈ U, j ∈ A`. -/
noncomputable def reassignedCP {n : ℕ} (U A : Finset (Fin n))
    (rawCU : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (rawCP : Matrix (Fin (2 * n)) (Fin n) ℝ)
    (rawCA : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (2 * n)) (Fin n) ℝ :=
  Matrix.of fun a j ↦
    let i := beadLocus a
    if i ∈ U ∧ j ∈ A then
      rawCU a (firstHomologIndex j) + rawCU a (secondHomologIndex j) + rawCP a j +
        rawCP (firstHomologIndex j) i * (rawCU a (firstHomologIndex j) /
          (rawCU (firstHomologIndex i) (firstHomologIndex j) +
            rawCU (secondHomologIndex i) (firstHomologIndex j))) +
        rawCP (secondHomologIndex j) i * (rawCU a (secondHomologIndex j) /
          (rawCU (firstHomologIndex i) (secondHomologIndex j) +
            rawCU (secondHomologIndex i) (secondHomologIndex j))) +
        rawCA i j * (rawCP a j / (rawCP (firstHomologIndex i) j + rawCP (secondHomologIndex i) j))
    else 0

/-- Reassigned ambiguous `n × n` contact matrix `C^A` supported on `i, j ∈ A`. -/
def reassignedCA {n : ℕ} (A : Finset (Fin n))
    (rawCU : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (rawCP : Matrix (Fin (2 * n)) (Fin n) ℝ)
    (rawCA : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i ∈ A ∧ j ∈ A then rawLocusPairContactSum rawCU rawCP rawCA i j else 0

@[simp, grind =] theorem reassignedCA_apply_of_mem {n : ℕ} {A : Finset (Fin n)}
    (rawCU : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (rawCP : Matrix (Fin (2 * n)) (Fin n) ℝ)
    (rawCA : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n} (hi : i ∈ A) (hj : j ∈ A) :
    reassignedCA A rawCU rawCP rawCA i j = rawLocusPairContactSum rawCU rawCP rawCA i j := by
  simp [reassignedCA, hi, hj]

/-- Conservation of total contacts under unambiguous locus-pair reassignment (`i, j ∈ U`). -/
theorem reassignedCU_sum_eq_rawLocusPairContactSum {n : ℕ} {U : Finset (Fin n)}
    (rawCU : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (rawCP : Matrix (Fin (2 * n)) (Fin n) ℝ)
    (rawCA : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n} (hi : i ∈ U) (hj : j ∈ U)
    (hRow₁ : rawCU (firstHomologIndex i) (firstHomologIndex j) +
      rawCU (firstHomologIndex i) (secondHomologIndex j) ≠ 0)
    (hRow₂ : rawCU (secondHomologIndex i) (firstHomologIndex j) +
      rawCU (secondHomologIndex i) (secondHomologIndex j) ≠ 0)
    (hCol₁ : rawCU (firstHomologIndex i) (firstHomologIndex j) +
      rawCU (secondHomologIndex i) (firstHomologIndex j) ≠ 0)
    (hCol₂ : rawCU (firstHomologIndex i) (secondHomologIndex j) +
      rawCU (secondHomologIndex i) (secondHomologIndex j) ≠ 0)
    (hTot : ambiguousCountMatrix rawCU i j ≠ 0) :
    ambiguousCountMatrix (reassignedCU U rawCU rawCP rawCA) i j =
      rawLocusPairContactSum rawCU rawCP rawCA i j := by
  simp only [ambiguousCountMatrix_apply] at hTot ⊢
  simp only [reassignedCU, Matrix.of_apply, beadLocus_firstHomologIndex,
    beadLocus_secondHomologIndex, hi, hj, and_self, ↓reduceIte, ambiguousCountMatrix_apply,
    rawLocusPairContactSum]
  field_simp [hRow₁, hRow₂, hCol₁, hCol₂, hTot]; ring

/-- Conservation of total contacts under partially ambiguous reassignment (`i ∈ U`, `j ∈ A`). -/
theorem reassignedCP_sum_eq_rawLocusPairContactSum {n : ℕ} {U A : Finset (Fin n)}
    (rawCU : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (rawCP : Matrix (Fin (2 * n)) (Fin n) ℝ)
    (rawCA : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n} (hi : i ∈ U) (hj : j ∈ A)
    (hCol₁ : rawCU (firstHomologIndex i) (firstHomologIndex j) +
      rawCU (secondHomologIndex i) (firstHomologIndex j) ≠ 0)
    (hCol₂ : rawCU (firstHomologIndex i) (secondHomologIndex j) +
      rawCU (secondHomologIndex i) (secondHomologIndex j) ≠ 0)
    (hCP : rawCP (firstHomologIndex i) j + rawCP (secondHomologIndex i) j ≠ 0) :
    reassignedCP U A rawCU rawCP rawCA (firstHomologIndex i) j +
        reassignedCP U A rawCU rawCP rawCA (secondHomologIndex i) j =
      rawLocusPairContactSum rawCU rawCP rawCA i j := by
  simp only [reassignedCP, Matrix.of_apply, beadLocus_firstHomologIndex,
    beadLocus_secondHomologIndex, hi, hj, and_self, ↓reduceIte, rawLocusPairContactSum]
  field_simp [hCol₁, hCol₂, hCP]; ring

end Papers.arxiv_2301_11764
