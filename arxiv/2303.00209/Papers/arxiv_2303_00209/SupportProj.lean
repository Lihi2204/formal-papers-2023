module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qipeng Liu, Ran Raz, Wei Zhan,
   "Memory-Sample Lower Bounds for Learning with Classical-Quantum Hybrid Memory",
   arXiv:2303.00209, https://arxiv.org/abs/2303.00209. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00209.Defs
public import Papers.arxiv_2303_00209.FidelityAndTruncation
public import Papers.arxiv_2303_00209.Whitening
public import Papers.arxiv_2303_00209.TruncatedProgram
public import Papers.arxiv_2303_00209.TargetSystem
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockDiagonalOrder
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace

/-!
# Support Projections and Loewner Truncation Propagation

This module defines the orthogonal support projection `supportProj` onto the positive eigenspace
of a Hermitian positive semidefinite matrix, proves its algebraic and Loewner dominance
properties, and establishes the truncation-propagation lemma `loewner_step_inf` used by the
repaired Loewner badness decomposition in `LoewnerBadness.lean`.
-/

public section

namespace Papers.arxiv_2303_00209

open Matrix Cslib.Quantum
open scoped MatrixOrder ComplexOrder Kronecker

section SupportProjection

variable {X V W : Type*}

theorem posSemidef_margVOfW [Fintype X]
    {ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ} (hρ : ρ.PosSemidef) (w : W) :
    (margVOfW ρ w).PosSemidef := by
  have h1 : margVOfW ρ w = partialTraceLeft (condXV ρ w) := by
    ext i j; simp [margVOfW_apply, partialTraceLeft_apply, condXV_apply]
  rw [h1]
  exact posSemidef_partialTraceLeft (posSemidef_condXV hρ w)

theorem smul_ofReal_posSemidef {ι : Type*} {c : ℝ} (hc : 0 ≤ c)
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : ((c : ℂ) • A).PosSemidef := by
  have hreal : (c : ℂ) • A = c • A := by ext i j; simp [Complex.real_smul]
  rw [hreal]
  exact hA.smul hc

theorem orthProj_loewner_mono [Fintype V]
    {Proj A B : Matrix V V ℂ} (hProj : IsOrthProj Proj) (hAB : A ≤ B) :
    Proj * A * Proj ≤ Proj * B * Proj := by
  rw [Matrix.le_iff] at hAB ⊢
  have h1 : Proj * B * Proj - Proj * A * Proj = Proj * (B - A) * Projᴴ := by
    rw [hProj.herm, mul_sub, sub_mul]
  rw [h1]
  exact hAB.mul_mul_conjTranspose_same Proj

theorem orthProj_trace_le [Fintype V]
    {Proj A : Matrix V V ℂ} (hProj : IsOrthProj Proj) (hA : A.PosSemidef) :
    (Proj * A * Proj).trace.re ≤ A.trace.re := by
  classical
  have htr_eq : (Proj * A * Proj).trace = (Proj * A).trace := by
    rw [trace_mul_comm (Proj * A) Proj, ← Matrix.mul_assoc, hProj.idemp]
  have hdiff : 0 ≤ ((1 - Proj) * A).trace.re :=
    (Complex.nonneg_iff.mp (hProj.one_sub.posSemidef.trace_mul_nonneg hA)).1
  rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re] at hdiff
  rw [htr_eq]
  linarith

/-- Orthogonal projection onto the support (positive eigenspace) of a Hermitian PSD matrix `A`. -/
noncomputable def supportProj [Fintype V] [DecidableEq V] {A : Matrix V V ℂ} (hA : A.PosSemidef) :
    Matrix V V ℂ :=
  let b := hA.isHermitian.eigenvectorBasis
  let lam := hA.isHermitian.eigenvalues
  Matrix.of fun i j =>
    ∑ k ∈ @Finset.filter V (fun k : V => 0 < lam k) (fun _ => Classical.propDecidable _)
      Finset.univ, (b k).ofLp i * star ((b k).ofLp j)

theorem supportProj_apply [Fintype V] [DecidableEq V] {A : Matrix V V ℂ} (hA : A.PosSemidef)
    (i j : V) :
    supportProj hA i j =
      ∑ k ∈ @Finset.filter V (fun k : V => 0 < hA.isHermitian.eigenvalues k)
          (fun _ => Classical.propDecidable _) Finset.univ,
        (hA.isHermitian.eigenvectorBasis k).ofLp i *
          star ((hA.isHermitian.eigenvectorBasis k).ofLp j) := by
  rfl

theorem supportProj_isOrthProj [Fintype V] [DecidableEq V] {A : Matrix V V ℂ} (hA : A.PosSemidef) :
    IsOrthProj (supportProj hA) := by
  classical
  let b := hA.isHermitian.eigenvectorBasis
  let lam := hA.isHermitian.eigenvalues
  refine ⟨?_, ?_⟩
  · apply Matrix.ext
    intro i j
    rw [conjTranspose_apply, supportProj_apply, supportProj_apply]
    simp only [star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  · apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, supportProj_apply]
    simp_rw [supportProj_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.sum_comm, Finset.sum_eq_single k]
    · have hnorm : ∑ a : V, star ((b k).ofLp a) * (b k).ofLp a = 1 := by
        have hsq : ∑ a : V, ‖(b k).ofLp a‖ ^ 2 = 1 := by
          rw [← EuclideanSpace.norm_sq_eq, b.orthonormal.1 k, one_pow]
        have hterm (a : V) : star ((b k).ofLp a) * (b k).ofLp a =
            ((‖(b k).ofLp a‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp only [hterm, ← Complex.ofReal_sum, hsq, Complex.ofReal_one]
      calc ∑ a : V, (b k).ofLp i * star ((b k).ofLp a) * ((b k).ofLp a * star ((b k).ofLp j))
          = (b k).ofLp i * star ((b k).ofLp j) * ∑ a : V, star ((b k).ofLp a) * (b k).ofLp a := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ => by ring
        _ = (b k).ofLp i * star ((b k).ofLp j) := by rw [hnorm, mul_one]
    · intro k' _ hne
      have horth : ∑ a : V, star ((b k).ofLp a) * (b k').ofLp a = 0 := by
        have h : inner ℂ (b k) (b k') = 0 := b.orthonormal.2 hne.symm
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h
        calc ∑ a : V, star ((b k).ofLp a) * (b k').ofLp a
            = ∑ a : V, (b k').ofLp a * star ((b k).ofLp a) :=
              Finset.sum_congr rfl fun a _ => mul_comm _ _
          _ = 0 := h
      calc ∑ a : V, (b k).ofLp i * star ((b k).ofLp a) * ((b k').ofLp a * star ((b k').ofLp j))
          = (b k).ofLp i * star ((b k').ofLp j) * ∑ a : V, star ((b k).ofLp a) * (b k').ofLp a := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ => by ring
        _ = 0 := by rw [horth, mul_zero]
    · intro h; exact absurd hk h

theorem supportProj_mul_self [Fintype V] [DecidableEq V] {A : Matrix V V ℂ} (hA : A.PosSemidef) :
    supportProj hA * A * supportProj hA = A := by
  classical
  let b := hA.isHermitian.eigenvectorBasis
  let lam := hA.isHermitian.eigenvalues
  have hspec : A = ∑ k : V, (lam k : ℂ) •
      (Matrix.of fun i j => (b k).ofLp i * star ((b k).ofLp j)) := by
    have h1 := hA.isHermitian.spectral_theorem
    apply Matrix.ext; intro i j
    have h2 := congrFun (congrFun h1 i) j
    rw [h2]
    simp only [Matrix.mul_apply, Unitary.conjStarAlgAut_apply, diagonal_apply,
      Matrix.star_eq_conjTranspose, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Finset.sum_mul]
    have hU : ∀ a k, (hA.isHermitian.eigenvectorUnitary : Matrix V V ℂ) a k = (b k).ofLp a :=
      fun a k => Matrix.IsHermitian.eigenvectorUnitary_apply hA.isHermitian a k
    simp_rw [conjTranspose_apply, hU]
    calc ∑ c : V, ∑ k : V, (b k).ofLp i * (if k = c then (lam k : ℂ) else 0) * star ((b c).ofLp j)
        = ∑ c : V, (b c).ofLp i * (lam c : ℂ) * star ((b c).ofLp j) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_eq_single c]
          · simp
          · intro k _ hk; simp [hk]
          · intro h; exact absurd (Finset.mem_univ c) h
      _ = ∑ k : V, (lam k : ℂ) * ((b k).ofLp i * star ((b k).ofLp j)) :=
          Finset.sum_congr rfl fun k _ => by ring
  have hP_b : ∀ k : V, supportProj hA *ᵥ (b k).ofLp = if 0 < lam k then (b k).ofLp else 0 := by
    intro k
    funext i
    rw [mulVec, dotProduct]
    simp_rw [supportProj_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hterm : ∀ k' : V,
        ∑ j : V, (b k').ofLp i * star ((b k').ofLp j) * (b k).ofLp j =
          if k' = k then (b k).ofLp i else 0 := by
      intro k'
      have horth : ∑ j : V, star ((b k').ofLp j) * (b k).ofLp j = if k' = k then 1 else 0 := by
        by_cases h : k' = k
        · subst h
          simp only [ite_true]
          have hsq : ∑ j : V, ‖(b k').ofLp j‖ ^ 2 = 1 := by
            rw [← EuclideanSpace.norm_sq_eq, b.orthonormal.1 k', one_pow]
          have ht (j : V) : star ((b k').ofLp j) * (b k').ofLp j =
              ((‖(b k').ofLp j‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          simp only [ht, ← Complex.ofReal_sum, hsq, Complex.ofReal_one]
        · simp only [h, ite_false]
          have h2 : inner ℂ (b k') (b k) = 0 := b.orthonormal.2 h
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h2
          calc ∑ j : V, star ((b k').ofLp j) * (b k).ofLp j
              = ∑ j : V, (b k).ofLp j * star ((b k').ofLp j) :=
                Finset.sum_congr rfl fun j _ => mul_comm _ _
            _ = 0 := h2
      calc ∑ j : V, (b k').ofLp i * star ((b k').ofLp j) * (b k).ofLp j
          = (b k').ofLp i * ∑ j : V, star ((b k').ofLp j) * (b k).ofLp j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = if k' = k then (b k).ofLp i else 0 := by rw [horth]; split_ifs with h <;> simp [h]
    change ∑ k' ∈ Finset.univ.filter (fun k : V => 0 < lam k),
        ∑ j : V, (b k').ofLp i * star ((b k').ofLp j) * (b k).ofLp j = _
    simp_rw [hterm]
    rw [Finset.sum_filter, Finset.sum_eq_single k]
    · by_cases hk : 0 < lam k <;> simp [hk]
    · intro k' _ hk'; simp [hk']
    · intro h; exact absurd (Finset.mem_univ k) h
  have hPA : supportProj hA * A = A := by
    calc supportProj hA * A
        = supportProj hA * ∑ k : V, (lam k : ℂ) •
            (Matrix.of fun i j => (b k).ofLp i * star ((b k).ofLp j)) :=
          congrArg (supportProj hA * ·) hspec
      _ = ∑ k : V, (lam k : ℂ) •
            (Matrix.of fun i j => (b k).ofLp i * star ((b k).ofLp j)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.mul_smul]
          apply Matrix.ext; intro i j
          simp only [Matrix.smul_apply, smul_eq_mul]
          have hmul :
              (supportProj hA * Matrix.of fun a c => (b k).ofLp a * star ((b k).ofLp c)) i j =
                (supportProj hA *ᵥ (b k).ofLp) i * star ((b k).ofLp j) := by
            simp only [Matrix.mul_apply, mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
            exact Finset.sum_congr rfl fun a _ => by ring
          rw [hmul, hP_b k]
          by_cases hk : 0 < lam k
          · simp [hk]
          · have hl0 : lam k = 0 := le_antisymm (not_lt.mp hk) (hA.eigenvalues_nonneg k)
            simp [hl0]
      _ = A := hspec.symm
  have hAP : A * supportProj hA = A := by
    have h := congrArg Matrix.conjTranspose hPA
    rwa [conjTranspose_mul, hA.isHermitian.eq, (supportProj_isOrthProj hA).herm] at h
  rw [hPA, hAP]

theorem supportProj_mul_dominated [Fintype V] [DecidableEq V] {A B : Matrix V V ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hBA : B ≤ A) :
    supportProj hA * B * supportProj hA = B := by
  have hP := supportProj_isOrthProj hA
  have hPB : B * (1 - supportProj hA) = 0 := by
    apply Matrix.ext; intro i j
    have hvec : B *ᵥ ((1 - supportProj hA) *ᵥ Pi.single j 1) = 0 := by
      refine posSemidef_mulVec_eq_zero_of_quadForm_eq_zero hB ?_
      set w := (1 - supportProj hA) *ᵥ Pi.single j 1
      have hAw : star w ⬝ᵥ (A *ᵥ w) = 0 := by
        have hA1 : A * (1 - supportProj hA) = 0 := by
          have hAP : A * supportProj hA = A := by
            have h := supportProj_mul_self hA
            calc A * supportProj hA = (supportProj hA * A * supportProj hA) * supportProj hA := by
                  rw [h]
              _ = supportProj hA * A * (supportProj hA * supportProj hA) := by
                  simp only [Matrix.mul_assoc]
              _ = supportProj hA * A * supportProj hA := by rw [hP.idemp]
              _ = A := h
          rw [mul_sub, Matrix.mul_one, hAP, sub_self]
        have hAw0 : A *ᵥ w = 0 := by simp only [w, mulVec_mulVec, hA1, zero_mulVec]
        rw [hAw0, dotProduct_zero]
      have hle : (star w ⬝ᵥ (B *ᵥ w)).re ≤ (star w ⬝ᵥ (A *ᵥ w)).re := by
        have hdiff := (Matrix.le_iff.mp hBA).dotProduct_mulVec_nonneg w
        have hre := (Complex.nonneg_iff.mp hdiff).1
        rw [sub_mulVec, dotProduct_sub, Complex.sub_re] at hre
        linarith
      have hnn := Complex.nonneg_iff.mp (hB.dotProduct_mulVec_nonneg w)
      rw [hAw, Complex.zero_re] at hle
      exact Complex.ext (le_antisymm hle hnn.1) hnn.2.symm
    rw [mulVec_mulVec] at hvec
    have hi := congrFun hvec i
    simpa [mulVec_single] using hi
  have hBP : B * supportProj hA = B := by
    have h1 : B - B * supportProj hA = 0 := by rwa [mul_sub, Matrix.mul_one] at hPB
    exact (sub_eq_zero.mp h1).symm
  have hPB' : supportProj hA * B = B := by
    have h := congrArg Matrix.conjTranspose hBP
    rwa [conjTranspose_mul, hB.isHermitian.eq, hP.herm] at h
  rw [hPB', hBP]

theorem supportProj_quadForm_pos [Fintype V] [DecidableEq V] {A : Matrix V V ℂ} (hA : A.PosSemidef)
    (u : EuclideanSpace ℂ V) (hne : WithLp.toLp 2 (supportProj hA *ᵥ u.ofLp) ≠ 0) :
    0 < (star (supportProj hA *ᵥ u.ofLp) ⬝ᵥ (A *ᵥ (supportProj hA *ᵥ u.ofLp))).re := by
  classical
  let b := hA.isHermitian.eigenvectorBasis
  let lam := hA.isHermitian.eigenvalues
  let S := Finset.univ.filter (fun k : V => 0 < lam k)
  let v : EuclideanSpace ℂ V := WithLp.toLp 2 (supportProj hA *ᵥ u.ofLp)
  have hv_eq : v = ∑ k ∈ S, inner ℂ (b k) u • b k := by
    ext i
    simp only [v, mulVec, dotProduct, supportProj_apply, WithLp.ofLp_sum, Finset.sum_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [b, Pi.star_apply]; ring
  have hAv : A *ᵥ v.ofLp = ∑ k ∈ S, ((lam k : ℂ) * inner ℂ (b k) u) • (b k).ofLp := by
    have hv_ofLp : v.ofLp = ∑ k ∈ S, inner ℂ (b k) u • (b k).ofLp := by
      funext i
      have h := congrArg (fun w : EuclideanSpace ℂ V => w.ofLp i) hv_eq
      simpa only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply] using h
    rw [hv_ofLp, mulVec_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hbv : A *ᵥ (b k).ofLp = (lam k : ℂ) • (b k).ofLp := by
      ext a
      simpa only [b, lam, Pi.smul_apply, smul_eq_mul, Complex.real_smul] using
        congrFun (hA.isHermitian.mulVec_eigenvectorBasis k) a
    rw [mulVec_smul, hbv, smul_smul, mul_comm]
  have hquad : (star v.ofLp ⬝ᵥ (A *ᵥ v.ofLp)).re = ∑ k ∈ S, lam k * ‖inner ℂ (b k) u‖ ^ 2 := by
    have hinner : star v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) = inner ℂ v (WithLp.toLp 2 (A *ᵥ v.ofLp)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hAv_lp : WithLp.toLp 2 (A *ᵥ v.ofLp) =
        ∑ k ∈ S, ((lam k : ℂ) * inner ℂ (b k) u) • b k := by
      ext i
      simp only [hAv, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply]
    rw [hinner, hAv_lp, hv_eq, sum_inner, Complex.re_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [inner_sum, Finset.sum_eq_single k]
    · rw [inner_smul_left, inner_smul_right]
      have h1 : inner ℂ (b k) (b k) = 1 := by
        rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 k]; simp
      rw [h1, mul_one]
      have hsq : starRingEnd ℂ (inner ℂ (b k) u) * inner ℂ (b k) u =
          ((‖inner ℂ (b k) u‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc (starRingEnd ℂ (inner ℂ (b k) u) * ((lam k : ℂ) * inner ℂ (b k) u)).re
          = ((lam k : ℂ) * (starRingEnd ℂ (inner ℂ (b k) u) * inner ℂ (b k) u)).re := by ring_nf
        _ = lam k * ‖inner ℂ (b k) u‖ ^ 2 := by
            rw [hsq, ← Complex.ofReal_mul, Complex.ofReal_re]
    · intro k' _ hne
      rw [inner_smul_left, inner_smul_right, b.orthonormal.2 hne.symm, mul_zero, mul_zero]
    · intro h; exact absurd hk h
  rw [show (star (supportProj hA *ᵥ u.ofLp) ⬝ᵥ (A *ᵥ (supportProj hA *ᵥ u.ofLp))).re =
      (star v.ofLp ⬝ᵥ (A *ᵥ v.ofLp)).re from rfl, hquad]
  have hex : ∃ k ∈ S, inner ℂ (b k) u ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    change v = 0
    rw [hv_eq]
    exact Finset.sum_eq_zero fun k hk => by rw [hall k hk, zero_smul]
  obtain ⟨k0, hk0, hne0⟩ := hex
  have hterm_pos : 0 < lam k0 * ‖inner ℂ (b k0) u‖ ^ 2 :=
    mul_pos (Finset.mem_filter.mp hk0).2 (sq_pos_of_pos (norm_pos_iff.mpr hne0))
  exact lt_of_lt_of_le hterm_pos
    (Finset.single_le_sum (f := fun k => lam k * ‖inner ℂ (b k) u‖ ^ 2)
      (fun k hk => mul_nonneg (Finset.mem_filter.mp hk).2.le (sq_nonneg _)) hk0)

theorem supportProj_subspace_of_proj [Fintype V] [DecidableEq V] {A C P2 : Matrix V V ℂ}
    (hA : A.PosSemidef) (hP2 : IsOrthProj P2) (heq : A = P2 * C * P2) :
    P2 * supportProj hA = supportProj hA ∧ supportProj hA * P2 = supportProj hA := by
  classical
  let b := hA.isHermitian.eigenvectorBasis
  let lam := hA.isHermitian.eigenvalues
  have hP2_b : ∀ k : V, 0 < lam k → P2 *ᵥ (b k).ofLp = (b k).ofLp := by
    intro k hk
    have hbv : A *ᵥ (b k).ofLp = (lam k : ℂ) • (b k).ofLp := by
      ext a
      simpa only [b, lam, Pi.smul_apply, smul_eq_mul, Complex.real_smul] using
        congrFun (hA.isHermitian.mulVec_eigenvectorBasis k) a
    have hP2A : P2 * A = A := by rw [heq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP2.idemp]
    have h1 : P2 *ᵥ ((lam k : ℂ) • (b k).ofLp) = (lam k : ℂ) • (b k).ofLp := by
      rw [← hbv, mulVec_mulVec, hP2A]
    rw [mulVec_smul] at h1
    have hne : (lam k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
    exact smul_right_injective (V → ℂ) hne h1
  have hL : P2 * supportProj hA = supportProj hA := by
    apply Matrix.ext; intro i j
    rw [Matrix.mul_apply, supportProj_apply]
    simp_rw [supportProj_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_pos : 0 < lam k := (Finset.mem_filter.mp hk).2
    have h2 := congrFun (hP2_b k hk_pos) i
    simp only [mulVec, dotProduct] at h2
    calc ∑ a : V, P2 i a * ((b k).ofLp a * star ((b k).ofLp j))
        = (∑ a : V, P2 i a * (b k).ofLp a) * star ((b k).ofLp j) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
      _ = (b k).ofLp i * star ((b k).ofLp j) := by rw [h2]
  have hR : supportProj hA * P2 = supportProj hA := by
    have h := congrArg Matrix.conjTranspose hL
    rwa [conjTranspose_mul, hP2.herm, (supportProj_isOrthProj hA).herm] at h
  exact ⟨hL, hR⟩

/-- Embed a `W`-indexed family of `V × V` matrices into a classical-on-`W` matrix on `V × W`. -/
def cqVWOfVBlocks [DecidableEq W] (B : W → Matrix V V ℂ) : Matrix (V × W) (V × W) ℂ :=
  fun p q => if p.2 = q.2 then B p.2 p.1 q.1 else 0

theorem cqVWOfVBlocks_apply [DecidableEq W] (B : W → Matrix V V ℂ) (p q : V × W) :
    cqVWOfVBlocks B p q = if p.2 = q.2 then B p.2 p.1 q.1 else 0 := by rfl

theorem cqVWOfVBlocks_mono [Finite V] [Finite W] [DecidableEq W]
    {B₁ B₂ : W → Matrix V V ℂ} (h : ∀ w, B₁ w ≤ B₂ w) :
    cqVWOfVBlocks B₁ ≤ cqVWOfVBlocks B₂ := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  rw [Matrix.le_iff]
  have hre : cqVWOfVBlocks B₂ - cqVWOfVBlocks B₁ = blockDiagonal (fun w => B₂ w - B₁ w) := by
    ext ⟨i, w⟩ ⟨j, w'⟩
    simp only [Matrix.sub_apply, cqVWOfVBlocks_apply, blockDiagonal_apply]
    by_cases hw : w = w'
    · subst hw; simp
    · simp [hw]
  rw [hre]
  exact posSemidef_blockDiagonal fun w => Matrix.le_iff.mp (h w)

theorem margVOfW_truncateCQ [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V]
    [DecidableEq W]
    (τ : Matrix (X × (V × W)) (X × (V × W)) ℂ) (G : EuclideanSpace ℂ V → W → Prop) (w : W) :
    let P := (chosenTruncationWitness (condXV τ w) (fun v => G v w)).projV
    margVOfW (truncateCQ τ G) w = P * margVOfW τ w * P := by
  intro P
  apply Matrix.ext; intro i j
  rw [margVOfW_apply, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, margVOfW_apply, Finset.sum_mul, Finset.mul_sum]
  have h1 : ∀ x : X, truncateCQ τ G (x, i, w) (x, j, w) =
      ∑ c : V, ∑ a : V, P i a * τ (x, a, w) (x, c, w) * P c j := by
    intro x
    have hc := congrFun (congrFun (condXV_truncateCQ τ G w) (x, i)) (x, j)
    rw [condXV_apply, truncateBipOfWitness_eq] at hc
    rw [hc, Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_eq_single x]
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [kroneckerMap_apply, Matrix.one_apply, condXV_apply, ite_true, one_mul, P]
      · intro y _ hy
        refine mul_eq_zero_of_left (Finset.sum_eq_zero fun a _ => ?_) _
        simp [kroneckerMap_apply, hy.symm]
      · intro h; exact absurd (Finset.mem_univ x) h
    · intro y _ hy
      refine Finset.sum_eq_zero fun c _ => ?_
      simp [kroneckerMap_apply, hy]
    · intro h; exact absurd (Finset.mem_univ x) h
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]

theorem margVOfW_sigmaOfTau_truncateCQ [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V]
    [DecidableEq W]
    (τ : Matrix (X × (V × W)) (X × (V × W)) ℂ) (G : EuclideanSpace ℂ V → W → Prop)
    (P : X → ℝ) (w : W) :
    let Proj := (chosenTruncationWitness (condXV τ w) (fun v => G v w)).projV
    margVOfW (sigmaOfTau (truncateCQ τ G) P) w = Proj * margVOfW (sigmaOfTau τ P) w * Proj := by
  intro Proj
  apply Matrix.ext; intro i j
  rw [margVOfW_apply, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, margVOfW_apply, sigmaOfTau_apply, Finset.sum_mul, Finset.mul_sum]
  have h1 : ∀ x : X, truncateCQ τ G (x, i, w) (x, j, w) =
      ∑ c : V, ∑ a : V, Proj i a * τ (x, a, w) (x, c, w) * Proj c j := by
    intro x
    have hc := congrFun (congrFun (condXV_truncateCQ τ G w) (x, i)) (x, j)
    rw [condXV_apply, truncateBipOfWitness_eq] at hc
    rw [hc, Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_eq_single x]
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [kroneckerMap_apply, Matrix.one_apply, condXV_apply, ite_true, one_mul, Proj]
      · intro y _ hy
        refine mul_eq_zero_of_left (Finset.sum_eq_zero fun a _ => ?_) _
        simp [kroneckerMap_apply, hy.symm]
      · intro h; exact absurd (Finset.mem_univ x) h
    · intro y _ hy
      refine Finset.sum_eq_zero fun c _ => ?_
      simp [kroneckerMap_apply, hy]
    · intro h; exact absurd (Finset.mem_univ x) h
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem margVOfW_applyOnVW [Fintype X] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (Φ : QuantumChannel (V × W)) {ρ : Matrix (X × (V × W)) (X × (V × W)) ℂ}
    (hρ : IsClassicalOnXW ρ) (w : W) :
    margVOfW (applyOnVW Φ ρ) w = condVOfVW (Φ (cqVWOfVBlocks (margVOfW ρ))) w := by
  have hsum_vw : ∑ x : X, condVW ρ x = cqVWOfVBlocks (margVOfW ρ) := by
    apply Matrix.ext
    rintro ⟨i, w1⟩ ⟨j, w2⟩
    rw [Matrix.sum_apply, cqVWOfVBlocks_apply]
    by_cases hw : w1 = w2
    · subst hw
      simp only [ite_true, margVOfW_apply, condVW_apply]
    · simp only [hw, ite_false]
      exact Finset.sum_eq_zero fun x _ => by
        rw [condVW_apply]; exact hρ.apply_eq_zero (Or.inr hw)
  apply Matrix.ext; intro i j
  rw [margVOfW_apply, condVOfVW_apply, ← hsum_vw]
  have hlin : (Φ (∑ x : X, condVW ρ x)) (i, w) (j, w) =
      ∑ x : X, (Φ (condVW ρ x)) (i, w) (j, w) := by
    change (Φ.toLinearMap (∑ x : X, condVW ρ x)) (i, w) (j, w) =
      ∑ x : X, (Φ.toLinearMap (condVW ρ x)) (i, w) (j, w)
    rw [map_sum Φ.toLinearMap, Matrix.sum_apply]
  rw [hlin]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hc := congrFun (congrFun (condVW_applyOnVW Φ ρ x) (i, w)) (j, w)
  simpa only [condVW_apply] using hc

end SupportProjection

/-! ### Loewner Badness Decomposition and Inductive Invariants -/

section LoewnerDecomposition

variable {X A V W : Type*}

/-- Support-projection propagation lemma for the `τ^{(t,⋆)} → τ^{(t,∘)} → τ^{(t,∞)}` truncation
substep: letting `P2' = supportProj (margVOfW τInf w)`, we have
`τInf_{V|w} = P2' τCirc_{V|w} P2'`, `σInf_{V|w} = P2' σCirc_{V|w} P2'`, and
`P2' τStar_{V|w} P2' ≤ (1 - 2^{-r})⁻¹ τInf_{V|w}`. -/
theorem loewner_step_inf [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    {τ : Matrix (X × (V × W)) (X × (V × W)) ℂ} (hτ : IsCQSystem τ)
    {ℓ r : ℝ} (hr : 1 ≤ r) {P : X → ℝ} (hP_dist : IsDistribution P) (w : W) :
    let τStar := tauStarOf τ ℓ
    let τCirc := tauCircOf τStar ℓ r
    let τInf := tauInfOf τStar τCirc ℓ r
    let hτInf : IsCQSystem τInf := by
      have hS : IsCQSystem (tauStarOf τ ℓ) := by
        rw [tauStarOf_eq]; exact truncateCQ_isCQSystem hτ _
      have hC : IsCQSystem (tauCircOf (tauStarOf τ ℓ) ℓ r) := tauCircOf_isCQSystem hS ℓ r
      change IsCQSystem (tauInfOf (tauStarOf τ ℓ) (tauCircOf (tauStarOf τ ℓ) ℓ r) ℓ r)
      rw [tauInfOf_eq]; exact truncateCQ_isCQSystem hC _
    let P2' := supportProj (posSemidef_margVOfW hτInf.partialDensity.posSemidef w)
    margVOfW τInf w = P2' * margVOfW τCirc w * P2' ∧
    margVOfW (sigmaOfTau τInf P) w = P2' * margVOfW (sigmaOfTau τCirc P) w * P2' ∧
    P2' * margVOfW τStar w * P2' ≤
      (((1 - (2 : ℝ) ^ (-r))⁻¹ : ℝ) : ℂ) • margVOfW τInf w := by
  intro τStar τCirc τInf hτInf P2'
  have hτStar : IsCQSystem τStar := by
    change IsCQSystem (tauStarOf τ ℓ)
    rw [tauStarOf_eq]; exact truncateCQ_isCQSystem hτ _
  have hP_nn : ∀ x, 0 ≤ P x := hP_dist.1
  have hP_le1 : ∀ x, P x ≤ 1 := fun x => by
    rw [← hP_dist.2]
    exact Finset.single_le_sum (fun y _ => hP_nn y) (Finset.mem_univ x)
  have h1mr_pos : 0 < 1 - (2 : ℝ) ^ (-r) := by
    have h1 : (2 : ℝ) ^ (-r) ≤ 1 / 2 := by
      calc (2 : ℝ) ^ (-r) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 / 2 := by norm_num
    linarith
  have hA_inf := posSemidef_margVOfW hτInf.partialDensity.posSemidef w
  have hP2' : IsOrthProj P2' := supportProj_isOrthProj hA_inf
  let wt2 := chosenTruncationWitness (condXV τCirc w)
    (fun v => propGInf τCirc ℓ r v w ∧ propGt τStar τCirc r v w)
  let P2 := wt2.projV
  have hP2_orth : IsOrthProj P2 := wt2.isOrthProj_projV
  have hinf_eq : margVOfW τInf w = P2 * margVOfW τCirc w * P2 := by
    simpa [τInf, tauInfOf_eq, wt2, P2] using
      margVOfW_truncateCQ τCirc (fun v w' => propGInf τCirc ℓ r v w' ∧ propGt τStar τCirc r v w') w
  have hsig_inf_eq : margVOfW (sigmaOfTau τInf P) w =
      P2 * margVOfW (sigmaOfTau τCirc P) w * P2 := by
    simpa [τInf, tauInfOf_eq, wt2, P2] using
      margVOfW_sigmaOfTau_truncateCQ τCirc
        (fun v w' => propGInf τCirc ℓ r v w' ∧ propGt τStar τCirc r v w') P w
  obtain ⟨hP2L, hP2R⟩ := supportProj_subspace_of_proj hA_inf hP2_orth hinf_eq
  have hpart1 : margVOfW τInf w = P2' * margVOfW τCirc w * P2' := by
    calc margVOfW τInf w = P2' * margVOfW τInf w * P2' := (supportProj_mul_self hA_inf).symm
      _ = P2' * (P2 * margVOfW τCirc w * P2) * P2' := by rw [hinf_eq]
      _ = (P2' * P2) * margVOfW τCirc w * (P2 * P2') := by simp only [Matrix.mul_assoc]
      _ = P2' * margVOfW τCirc w * P2' := by rw [hP2R, hP2L]
  have hsig_le_inf : margVOfW (sigmaOfTau τInf P) w ≤ margVOfW τInf w := by
    rw [Matrix.le_iff]
    have hsub : margVOfW τInf w - margVOfW (sigmaOfTau τInf P) w =
        ∑ x : X, ((1 - P x : ℝ) : ℂ) • condV τInf x w := by
      ext i j
      simp only [Matrix.sub_apply, margVOfW_apply, sigmaOfTau_apply, Real.mul_self_sqrt (hP_nn _),
        ← Finset.sum_sub_distrib, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, condV_apply]
      refine Finset.sum_congr rfl fun x _ => by push_cast; ring
    rw [hsub]
    exact posSemidef_sum _ fun x _ =>
      smul_ofReal_posSemidef (sub_nonneg.mpr (hP_le1 x))
        (posSemidef_condV hτInf.partialDensity.posSemidef x w)
  have hsig_psd : (margVOfW (sigmaOfTau τInf P) w).PosSemidef := by
    have h1 : margVOfW (sigmaOfTau τInf P) w = partialTraceLeft (condXV (sigmaOfTau τInf P) w) := by
      ext i j; simp [margVOfW_apply, partialTraceLeft_apply, condXV_apply]
    rw [h1, condXV_sigmaOfTau]
    exact posSemidef_partialTraceLeft
      (sigmaBipOfTau_posSemidef (posSemidef_condXV hτInf.partialDensity.posSemidef w) P)
  have hpart2 : margVOfW (sigmaOfTau τInf P) w = P2' * margVOfW (sigmaOfTau τCirc P) w * P2' := by
    calc margVOfW (sigmaOfTau τInf P) w
        = P2' * margVOfW (sigmaOfTau τInf P) w * P2' :=
          (supportProj_mul_dominated hA_inf hsig_psd hsig_le_inf).symm
      _ = P2' * (P2 * margVOfW (sigmaOfTau τCirc P) w * P2) * P2' := by rw [hsig_inf_eq]
      _ = (P2' * P2) * margVOfW (sigmaOfTau τCirc P) w * (P2 * P2') := by
          simp only [Matrix.mul_assoc]
      _ = P2' * margVOfW (sigmaOfTau τCirc P) w * P2' := by rw [hP2R, hP2L]
  have hpart3 : P2' * margVOfW τStar w * P2' ≤
      (((1 - (2 : ℝ) ^ (-r))⁻¹ : ℝ) : ℂ) • margVOfW τInf w := by
    have hAstar := posSemidef_margVOfW hτStar.partialDensity.posSemidef w
    have hHdiff : ((((1 - (2 : ℝ) ^ (-r))⁻¹ : ℝ) : ℂ) • margVOfW τInf w -
        P2' * margVOfW τStar w * P2').IsHermitian := by
      refine IsHermitian.sub ?_ ?_
      · change ((((1 - (2 : ℝ) ^ (-r))⁻¹ : ℝ) : ℂ) • margVOfW τInf w)ᴴ = _
        rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA_inf.isHermitian.eq]
      · change (P2' * margVOfW τStar w * P2')ᴴ = _
        rw [conjTranspose_mul, conjTranspose_mul, hP2'.herm, hAstar.isHermitian.eq,
          Matrix.mul_assoc]
    rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
    refine ⟨hHdiff, fun x => ?_⟩
    have hquad_conj : ∀ (y : V → ℂ) (M0 Proj : Matrix V V ℂ), Projᴴ = Proj →
        star y ⬝ᵥ ((Proj * M0 * Proj) *ᵥ y) = star (Proj *ᵥ y) ⬝ᵥ (M0 *ᵥ (Proj *ᵥ y)) := by
      intro y M0 Proj hProj
      calc star y ⬝ᵥ ((Proj * M0 * Proj) *ᵥ y)
          = star y ⬝ᵥ (Projᴴ *ᵥ (M0 *ᵥ (Proj *ᵥ y))) := by
            rw [hProj, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
        _ = (star y ᵥ* Projᴴ) ⬝ᵥ (M0 *ᵥ (Proj *ᵥ y)) := dotProduct_mulVec _ _ _
        _ = star (Proj *ᵥ y) ⬝ᵥ (M0 *ᵥ (Proj *ᵥ y)) := by rw [star_mulVec]
    set v : EuclideanSpace ℂ V := WithLp.toLp 2 (P2' *ᵥ x)
    have hq_star := hquad_conj x (margVOfW τStar w) P2' hP2'.herm
    have hq_inf : star x ⬝ᵥ (margVOfW τInf w *ᵥ x) =
        star v.ofLp ⬝ᵥ (margVOfW τCirc w *ᵥ v.ofLp) := by
      rw [hpart1]; exact hquad_conj x (margVOfW τCirc w) P2' hP2'.herm
    have him0 : (star x ⬝ᵥ ((((1 - (2 : ℝ) ^ (-r))⁻¹ : ℝ) : ℂ) • margVOfW τInf w -
        P2' * margVOfW τStar w * P2') *ᵥ x).im = 0 := by
      set D := (((1 - (2 : ℝ) ^ (-r))⁻¹ : ℝ) : ℂ) • margVOfW τInf w - P2' * margVOfW τStar w * P2'
      have hconj : star (star x ⬝ᵥ (D *ᵥ x)) = star x ⬝ᵥ (D *ᵥ x) := by
        calc star (star x ⬝ᵥ (D *ᵥ x))
            = star (D *ᵥ x) ⬝ᵥ x := by rw [star_dotProduct, star_star]
          _ = (star x ᵥ* Dᴴ) ⬝ᵥ x := by rw [star_mulVec]
          _ = star x ⬝ᵥ (D *ᵥ x) := by rw [hHdiff.eq, ← dotProduct_mulVec]
      exact Complex.conj_eq_iff_im.mp (by simpa only [Complex.star_def] using hconj)
    rw [Complex.nonneg_iff]
    refine ⟨?_, him0.symm⟩
    rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, hq_inf, hq_star,
      Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    by_cases hv0 : v = 0
    · have hof0 : P2' *ᵥ x = 0 := by
        funext a; exact congrArg (fun u : EuclideanSpace ℂ V => u.ofLp a) hv0
      simp [v, hof0]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let u : EuclideanSpace ℂ V := ((‖v‖⁻¹ : ℝ) : ℂ) • v
      have hu_norm : ‖u‖ = 1 := by
        simp only [u, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hv_pos)]
        exact inv_mul_cancel₀ hv_pos.ne'
      have hP2v : P2 *ᵥ v.ofLp = v.ofLp := by
        change P2 *ᵥ (P2' *ᵥ x) = P2' *ᵥ x
        rw [mulVec_mulVec, hP2L]
      have hP2u : WithLp.toLp 2 (orthCompProj wt2.vecs *ᵥ u.ofLp) = u := by
        rw [← wt2.projV_eq]
        ext a
        have h1 : P2 *ᵥ u.ofLp = u.ofLp := by
          simp only [u, WithLp.ofLp_smul, mulVec_smul, hP2v]
        exact congrFun h1 a
      have hu_orth : ∀ i : Fin wt2.vecs.length, inner ℂ wt2.vecs[i] u = 0 := fun i => by
        rw [← hP2u]
        exact inner_vecs_orthCompProj_mulVec wt2.vecs wt2.orthonormal u i
      have hv_inf_pos : 0 < (star v.ofLp ⬝ᵥ (margVOfW τInf w *ᵥ v.ofLp)).re :=
        supportProj_quadForm_pos hA_inf (WithLp.toLp 2 x) hv0
      have hv_circ_pos : 0 < (star v.ofLp ⬝ᵥ (margVOfW τCirc w *ᵥ v.ofLp)).re := by
        have heq_v : star v.ofLp ⬝ᵥ (margVOfW τInf w *ᵥ v.ofLp) =
            star v.ofLp ⬝ᵥ (margVOfW τCirc w *ᵥ v.ofLp) := by
          rw [hinf_eq, hquad_conj v.ofLp (margVOfW τCirc w) P2 hP2_orth.herm, hP2v]
        rwa [← heq_v]
      have hscale_quad : ∀ (M0 : Matrix V V ℂ),
          (star u.ofLp ⬝ᵥ (M0 *ᵥ u.ofLp)).re =
            (‖v‖⁻¹) ^ 2 * (star v.ofLp ⬝ᵥ (M0 *ᵥ v.ofLp)).re := by
        intro M0
        have h1 : star u.ofLp ⬝ᵥ (M0 *ᵥ u.ofLp) =
            (((‖v‖⁻¹ : ℝ) ^ 2 : ℝ) : ℂ) * (star v.ofLp ⬝ᵥ (M0 *ᵥ v.ofLp)) := by
          simp only [u, WithLp.ofLp_smul, star_smul, mulVec_smul, dotProduct_smul,
            smul_dotProduct, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
          push_cast; ring
        rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hu_circ_pos : 0 < (condXOfVecBip (condXV τCirc w) u).trace.re := by
        rw [← condXOfVec_eq_condXOfVecBip, trace_condXOfVec_eq_quadForm, hscale_quad]
        positivity
      have hGt_u : propGt τStar τCirc r u w := (wt2.complete u hu_norm hu_orth hu_circ_pos).2
      rw [propGt_iff, trace_condXOfVec_eq_quadForm, trace_condXOfVec_eq_quadForm,
        hscale_quad, hscale_quad] at hGt_u
      have hinv_pos : 0 < (‖v‖⁻¹) ^ 2 := by positivity
      have hGt_v : (1 - (2 : ℝ) ^ (-r)) * (star v.ofLp ⬝ᵥ (margVOfW τStar w *ᵥ v.ofLp)).re ≤
          (star v.ofLp ⬝ᵥ (margVOfW τCirc w *ᵥ v.ofLp)).re :=
        le_of_mul_le_mul_left (by linarith) hinv_pos
      have hfin : (star v.ofLp ⬝ᵥ (margVOfW τStar w *ᵥ v.ofLp)).re ≤
          (1 - (2 : ℝ) ^ (-r))⁻¹ * (star v.ofLp ⬝ᵥ (margVOfW τCirc w *ᵥ v.ofLp)).re := by
        rw [le_inv_mul_iff₀ h1mr_pos]
        exact hGt_v
      change 0 ≤ (1 - (2 : ℝ) ^ (-r))⁻¹ * (star v.ofLp ⬝ᵥ (margVOfW τCirc w *ᵥ v.ofLp)).re -
        (star v.ofLp ⬝ᵥ (margVOfW τStar w *ᵥ v.ofLp)).re
      linarith
  exact ⟨hpart1, hpart2, hpart3⟩


end LoewnerDecomposition

end Papers.arxiv_2303_00209
