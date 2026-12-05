module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arne Bouillon, Giovanni Samaey, Karl
   Meerbergen, "Diagonalization-Based Preconditioners and Generalized Convergence Bounds for
   ParaOpt", arXiv:2304.09235, https://arxiv.org/abs/2304.09235, DOI:
   https://doi.org/10.1137/23m1571423. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.Order.IntermediateValue
public import Papers.arxiv_2304_09235.ModalDecomposition

/-!
# Terminal-Cost Convergence Bound, Section 6 Proof, and Errata 4–5 (`arXiv:2304.09235`)

Formalizes Section 6 (`src/proof-tc/proof-tc.tex:1-91`) and Theorem 3.8
(`src/conv/conv.tex:24-35`), with counterexamples and sharp repairs for Errata 4 and 5, of
Bouillon, Samaey, and Meerbergen (`arXiv:2304.09235`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2304_09235

open scoped Matrix ENNReal

/-! ### Section 6.1: Non-real eigenvalues, Lemma 6.1, Equation (6.6), and Erratum 4 -/

/-- Terminal-cost block pencil `[[B̃, ψ̃ I], [-E, B̃ᵀ]]⁻¹ [[B, ψ I], [-E, Bᵀ]]` (Lemma 6.1). -/
noncomputable def terminalPencilMatrix (Lhat : ℕ) [NeZero Lhat]
    (Btilde B : Matrix (Fin Lhat) (Fin Lhat) ℝ) (ψtilde ψ : ℝ) :
    Matrix (Fin Lhat ⊕ Fin Lhat) (Fin Lhat ⊕ Fin Lhat) ℝ :=
  (Matrix.fromBlocks Btilde (ψtilde • 1) (-lastDiagUnit Lhat) Btildeᵀ)⁻¹ *
    Matrix.fromBlocks B (ψ • 1) (-lastDiagUnit Lhat) Bᵀ
theorem terminalPencilMatrix_def (Lhat : ℕ) [NeZero Lhat]
    (Btilde B : Matrix (Fin Lhat) (Fin Lhat) ℝ) (ψtilde ψ : ℝ) :
    terminalPencilMatrix Lhat Btilde B ψtilde ψ =
      (Matrix.fromBlocks Btilde (ψtilde • 1) (-lastDiagUnit Lhat) Btildeᵀ)⁻¹ *
        Matrix.fromBlocks B (ψ • 1) (-lastDiagUnit Lhat) Bᵀ := by rfl
theorem terminalModalIterMatrix_eq_one_sub_terminalPencilMatrix (Lhat : ℕ) [NeZero Lhat]
    (φtilde ψtilde φ ψ : ℝ) :
    terminalModalIterMatrix Lhat φtilde ψtilde φ ψ =
      1 - terminalPencilMatrix Lhat (bidiagSub Lhat φtilde) (bidiagSub Lhat φ) ψtilde ψ := by
  rw [terminalModalIterMatrix_def, terminalModalMatrix_def, terminalModalMatrix_def,
    terminalPencilMatrix_def]

private noncomputable def complexL2NormSq {n : ℕ} (v : Fin n → ℂ) : ℝ := ∑ i : Fin n, ‖v i‖ ^ 2
private lemma complexL2NormSq_nonneg {n : ℕ} (v : Fin n → ℂ) : 0 ≤ complexL2NormSq v :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖v i‖
private lemma complexL2NormSq_eq_zero_iff {n : ℕ} (v : Fin n → ℂ) :
    complexL2NormSq v = 0 ↔ v = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg ‖v i‖).trans (by simp [funext_iff])
private lemma map_ofReal_one {n : Type*} [DecidableEq n] :
    (1 : Matrix n n ℝ).map Complex.ofReal = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
private lemma map_ofReal_add {m n : Type*} (X Y : Matrix m n ℝ) :
    (X + Y).map Complex.ofReal = X.map Complex.ofReal + Y.map Complex.ofReal := by ext; simp
private lemma map_ofReal_sub {m n : Type*} (X Y : Matrix m n ℝ) :
    (X - Y).map Complex.ofReal = X.map Complex.ofReal - Y.map Complex.ofReal := by ext; simp
private lemma map_ofReal_neg {m n : Type*} (X : Matrix m n ℝ) :
    (-X).map Complex.ofReal = -(X.map Complex.ofReal) := by ext; simp
private lemma map_ofReal_smul {m n : Type*} (c : ℝ) (X : Matrix m n ℝ) :
    (c • X).map Complex.ofReal = (c : ℂ) • X.map Complex.ofReal := by ext; simp
private lemma map_ofReal_mul {l m n : Type*} [Fintype m] (X : Matrix l m ℝ) (Y : Matrix m n ℝ) :
    (X * Y).map Complex.ofReal = X.map Complex.ofReal * Y.map Complex.ofReal := by
  ext; simp [Matrix.mul_apply]
private lemma map_ofReal_transpose_eq_conjTranspose {m n : Type*} (A : Matrix m n ℝ) :
    (Aᵀ).map Complex.ofReal = (A.map Complex.ofReal)ᴴ := by ext; simp
private lemma map_ofReal_fromBlocks {m n : Type*} (A : Matrix m m ℝ) (B : Matrix m n ℝ)
    (C : Matrix n m ℝ) (D : Matrix n n ℝ) :
    (Matrix.fromBlocks A B C D).map Complex.ofReal =
      Matrix.fromBlocks (A.map Complex.ofReal) (B.map Complex.ofReal)
        (C.map Complex.ofReal) (D.map Complex.ofReal) := by ext (i | i) (j | j) <;> rfl
private lemma eq_zero_of_isUnit_map_ofReal_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsUnit M) {z : ι → ℂ} (hz : (M.map Complex.ofReal) *ᵥ z = 0) :
    z = 0 := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hre := congrArg (M⁻¹ *ᵥ ·) (funext fun i ↦ by
    simpa [Matrix.mulVec, dotProduct] using congrArg Complex.re (congrFun hz i) :
      M *ᵥ (fun j ↦ (z j).re) = 0)
  have him := congrArg (M⁻¹ *ᵥ ·) (funext fun i ↦ by
    simpa [Matrix.mulVec, dotProduct] using congrArg Complex.im (congrFun hz i) :
      M *ᵥ (fun j ↦ (z j).im) = 0)
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hre him
  exact funext fun j ↦ Complex.ext (congrFun hre j) (congrFun him j)
private lemma lastDiagUnit_mulVec {R : Type*} [Semiring R] (Lhat : ℕ) [NeZero Lhat]
    (v : Fin Lhat → R) : (lastDiagUnit Lhat : Matrix (Fin Lhat) (Fin Lhat) R) *ᵥ v =
      Pi.single (lastTimeIdx Lhat) (v (lastTimeIdx Lhat)) := by
  ext i; rw [Matrix.mulVec, dotProduct]
  by_cases hi : i = lastTimeIdx Lhat
  · subst hi; rw [Finset.sum_eq_single (lastTimeIdx Lhat)]
    · simp
    · intro j _ hj; simp [hj]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · rw [Pi.single_eq_of_ne hi]; exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
private lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
private lemma star_dotProduct_self_eq_complexL2NormSq {n : ℕ} (u : Fin n → ℂ) :
    star u ⬝ᵥ u = (complexL2NormSq u : ℂ) := by
  rw [dotProduct, complexL2NormSq, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.star_apply, star_mul_self_eq_norm_sq]
private lemma star_dotProduct_gram_ofReal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℂ) : star v ⬝ᵥ (((Aᵀ * A).map Complex.ofReal) *ᵥ v) =
      (complexL2NormSq ((A.map Complex.ofReal) *ᵥ v) : ℂ) := by
  rw [map_ofReal_mul, map_ofReal_transpose_eq_conjTranspose, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star,
    star_dotProduct_self_eq_complexL2NormSq]
private lemma star_dotProduct_lastDiagUnit_ofReal (Lhat : ℕ) [NeZero Lhat] (v : Fin Lhat → ℂ) :
    star v ⬝ᵥ (((lastDiagUnit Lhat : Matrix (Fin Lhat) (Fin Lhat) ℝ).map Complex.ofReal) *ᵥ v) =
      (‖v (lastTimeIdx Lhat)‖ ^ 2 : ℂ) := by
  have hm : ((lastDiagUnit Lhat : Matrix (Fin Lhat) (Fin Lhat) ℝ).map Complex.ofReal) =
      (lastDiagUnit Lhat : Matrix (Fin Lhat) (Fin Lhat) ℂ) := by
    ext i j; by_cases h : i = lastTimeIdx Lhat ∧ j = lastTimeIdx Lhat <;> simp [h]
  rw [hm, lastDiagUnit_mulVec, dotProduct_single, Pi.star_apply,
    star_mul_self_eq_norm_sq, Complex.ofReal_pow]
private lemma exists_complex_eigenvector_of_mem_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} {μ : ℂ} (hμ : μ ∈ spectrum ℂ X) :
    ∃ z : ι → ℂ, z ≠ 0 ∧ X *ᵥ z = μ • z := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hμ
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hμ with ⟨z, hz, hMz⟩
  exact ⟨z, hz, (sub_eq_zero.mp (by
    simpa [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]
      using hMz)).symm⟩
private lemma mem_spectrum_of_mulVec_eq_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} {μ : ℂ} {z : ι → ℂ} (hz : z ≠ 0) (hXz : X *ᵥ z = μ • z) :
    μ ∈ spectrum ℂ X := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨z, hz, by
    simp [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, hXz]⟩
private lemma norm_one_sub_sq_of_complex_quadratic {a b c : ℝ} {θ : ℂ}
    (ha : a ≠ 0) (him : θ.im ≠ 0) (hq : (a : ℂ) * θ ^ 2 - (b : ℂ) * θ + (c : ℂ) = 0) :
    ‖1 - θ‖ ^ 2 = (a - b + c) / a := by
  have hq_conj : (a : ℂ) * (star θ) ^ 2 - (b : ℂ) * star θ + (c : ℂ) = 0 := by
    simpa using congrArg star hq
  have hfac : (θ - star θ) *
      ((a : ℂ) * (star (1 - θ) * (1 - θ)) - ((a - b + c : ℝ) : ℂ)) = 0 := by
    rw [star_sub, star_one]; push_cast; linear_combination (star θ - 1) * hq - (θ - 1) * hq_conj
  have hne : θ - star θ ≠ 0 := fun h ↦ him (by
    have h1 := congrArg Complex.im h; simp [RCLike.star_def] at h1; linarith)
  have h0 := (mul_eq_zero.mp hfac).resolve_left hne
  rw [star_mul_self_eq_norm_sq, ← Complex.ofReal_mul, ← Complex.ofReal_sub] at h0
  exact eq_div_of_mul_eq ha (by linarith [Complex.ofReal_eq_zero.mp h0])
private lemma denom_pos_of_isUnit_terminalBlocks {Lhat : ℕ} [NeZero Lhat]
    {Btilde : Matrix (Fin Lhat) (Fin Lhat) ℝ} {ψtilde : ℝ}
    (hAtilde : IsUnit (Matrix.fromBlocks Btilde (ψtilde • 1) (-lastDiagUnit Lhat) Btildeᵀ))
    (hψtilde : 0 ≤ ψtilde) {v : Fin Lhat → ℂ} (hv : v ≠ 0) :
    0 < complexL2NormSq ((Btilde.map Complex.ofReal) *ᵥ v) +
      ψtilde * ‖v (lastTimeIdx Lhat)‖ ^ 2 := by
  have h1 := complexL2NormSq_nonneg ((Btilde.map Complex.ofReal) *ᵥ v)
  have h2 : 0 ≤ ψtilde * ‖v (lastTimeIdx Lhat)‖ ^ 2 := mul_nonneg hψtilde (sq_nonneg _)
  by_contra hnot
  have hBv : (Btilde.map Complex.ofReal) *ᵥ v = 0 :=
    (complexL2NormSq_eq_zero_iff _).mp (by linarith [not_lt.mp hnot])
  rcases eq_or_lt_of_le hψtilde with rfl | hψpos
  · have hdetA := (Matrix.isUnit_iff_isUnit_det _).mp (by simpa using hAtilde :
      IsUnit (Matrix.fromBlocks Btilde (0 : Matrix (Fin Lhat) (Fin Lhat) ℝ)
        (-lastDiagUnit Lhat) Btildeᵀ))
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_transpose] at hdetA
    exact hv (eq_zero_of_isUnit_map_ofReal_mulVec
      ((Matrix.isUnit_iff_isUnit_det Btilde).mpr (isUnit_of_mul_isUnit_left hdetA)) hBv)
  · have hlast : v (lastTimeIdx Lhat) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [not_lt.mp hnot]))
    have hEv : ((lastDiagUnit Lhat : Matrix (Fin Lhat) (Fin Lhat) ℝ).map Complex.ofReal) *ᵥ v =
        0 := by
      have hm : ((lastDiagUnit Lhat : Matrix (Fin Lhat) (Fin Lhat) ℝ).map Complex.ofReal) =
          lastDiagUnit Lhat := by
        ext i j; by_cases h : i = lastTimeIdx Lhat ∧ j = lastTimeIdx Lhat <;> simp [h]
      rw [hm, lastDiagUnit_mulVec, hlast, Pi.single_zero]
    have hz : ((Matrix.fromBlocks Btilde (ψtilde • 1)
        (-lastDiagUnit Lhat) Btildeᵀ).map Complex.ofReal) *ᵥ (Sum.elim v 0) = 0 := by
      rw [map_ofReal_fromBlocks, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
        hBv, map_ofReal_neg, Matrix.neg_mulVec, hEv]; simp
    exact hv (funext fun l ↦
      congrFun (eq_zero_of_isUnit_map_ofReal_mulVec hAtilde hz) (Sum.inl l))

/-- **Lemma 6.1 (repaired, matching Eq. (6.5))**: for any eigenvalue `θ` with `θ.im ≠ 0` of
`[[B̃, ψ̃ I], [-E, B̃ᵀ]]⁻¹ [[B, ψ I], [-E, Bᵀ]]` (`0 ≤ ψ̃` and nonsingular left factor), there
exists `v ≠ 0` with strictly positive denominator such that
`|1 - θ|² = (v* ((B - B̃)ᵀ(B - B̃)) v) / (v* (B̃ᵀ B̃ + ψ̃ E) v)`
(`src/proof-tc/proof-tc.tex:51`). -/
theorem lemma6_1_nonreal_eigenvalue_norm_sub_one_sq (Lhat : ℕ) [NeZero Lhat]
    (B Btilde : Matrix (Fin Lhat) (Fin Lhat) ℝ) (ψ ψtilde : ℝ)
    (hAtilde : IsUnit (Matrix.fromBlocks Btilde (ψtilde • 1) (-lastDiagUnit Lhat) Btildeᵀ))
    (hψtilde : 0 ≤ ψtilde) {θ : ℂ}
    (hθ : θ ∈ spectrum ℂ ((terminalPencilMatrix Lhat Btilde B ψtilde ψ).map Complex.ofReal))
    (him : θ.im ≠ 0) :
    let M1 := ((B - Btilde)ᵀ * (B - Btilde)).map Complex.ofReal
    let M2 := (Btildeᵀ * Btilde + ψtilde • lastDiagUnit Lhat).map Complex.ofReal
    ∃ v : Fin Lhat → ℂ, v ≠ 0 ∧ 0 < (star v ⬝ᵥ (M2 *ᵥ v)).re ∧
      (‖1 - θ‖ ^ 2 : ℂ) = (star v ⬝ᵥ (M1 *ᵥ v)) / (star v ⬝ᵥ (M2 *ᵥ v)) ∧
      ‖1 - θ‖ ^ 2 = (star v ⬝ᵥ (M1 *ᵥ v)).re / (star v ⬝ᵥ (M2 *ᵥ v)).re := by
  intro M1 M2
  set Atilde := Matrix.fromBlocks Btilde (ψtilde • 1) (-lastDiagUnit Lhat) Btildeᵀ
  set A := Matrix.fromBlocks B (ψ • 1) (-lastDiagUnit Lhat) Bᵀ
  let BC := B.map Complex.ofReal; let BtC := Btilde.map Complex.ofReal
  let EC := (lastDiagUnit Lhat : Matrix (Fin Lhat) (Fin Lhat) ℝ).map Complex.ofReal
  rcases exists_complex_eigenvector_of_mem_spectrum hθ with ⟨z, hz, hMz⟩
  have hAtilde_mul : Atilde * terminalPencilMatrix Lhat Btilde B ψtilde ψ = A := by
    rw [terminalPencilMatrix_def, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hAtilde), Matrix.one_mul]
  have hAz : (A.map Complex.ofReal) *ᵥ z = θ • ((Atilde.map Complex.ofReal) *ᵥ z) := by
    rw [← hAtilde_mul, map_ofReal_mul, ← Matrix.mulVec_mulVec, hMz, Matrix.mulVec_smul]
  let v0 : Fin Lhat → ℂ := z ∘ Sum.inl; let w0 : Fin Lhat → ℂ := z ∘ Sum.inr
  have hz_elim : Sum.elim v0 w0 = z := Sum.elim_comp_inl_inr z
  have hblocks : Sum.elim (BC *ᵥ v0 + (ψ : ℂ) • w0) (-(EC *ᵥ v0) + BCᴴ *ᵥ w0) =
      θ • Sum.elim (BtC *ᵥ v0 + (ψtilde : ℂ) • w0) (-(EC *ᵥ v0) + BtCᴴ *ᵥ w0) := by
    have h1 := hAz; rw [← hz_elim] at h1; dsimp [A, Atilde] at h1
    rw [map_ofReal_fromBlocks, map_ofReal_fromBlocks, Matrix.fromBlocks_mulVec,
      Matrix.fromBlocks_mulVec, map_ofReal_smul, map_ofReal_smul, map_ofReal_one, map_ofReal_neg,
      map_ofReal_transpose_eq_conjTranspose, map_ofReal_transpose_eq_conjTranspose] at h1
    simpa [BC, BtC, EC, Matrix.smul_mulVec, Matrix.neg_mulVec] using h1
  have htop : BC *ᵥ v0 + (ψ : ℂ) • w0 = θ • (BtC *ᵥ v0 + (ψtilde : ℂ) • w0) :=
    funext fun l ↦ congrFun hblocks (Sum.inl l)
  have hbot : -(EC *ᵥ v0) + BCᴴ *ᵥ w0 = θ • (-(EC *ᵥ v0) + BtCᴴ *ᵥ w0) :=
    funext fun l ↦ congrFun hblocks (Sum.inr l)
  have hex_v : ∃ v : Fin Lhat → ℂ, v ≠ 0 ∧ (BCᴴ - θ • BtCᴴ) *ᵥ ((θ • BtC - BC) *ᵥ v) =
        (((ψ : ℂ) - θ * (ψtilde : ℂ)) * (1 - θ)) • (EC *ᵥ v) := by
    by_cases hψθ : (ψ : ℂ) - θ * (ψtilde : ℂ) = 0
    · have hψt0 : ψtilde = 0 := by
        have him0 := congrArg Complex.im hψθ; simp at him0; exact him0.resolve_left him
      have hψ0 : ψ = 0 := by subst hψt0; simpa using hψθ
      have hex_ker : ∃ v : Fin Lhat → ℂ, v ≠ 0 ∧ (θ • BtC - BC) *ᵥ v = 0 := by
        by_cases hv0 : v0 = 0
        · have hw0 : w0 ≠ 0 := fun hw ↦ hz (by rw [← hz_elim, hv0, hw]; ext (l | l) <;> rfl)
          have hbot0 : (θ • BtC - BC)ᵀ *ᵥ w0 = 0 := by
            rw [show (θ • BtC - BC)ᵀ = θ • (Btildeᵀ).map Complex.ofReal - (Bᵀ).map Complex.ofReal
              by ext; simp [BC, BtC], map_ofReal_transpose_eq_conjTranspose,
              map_ofReal_transpose_eq_conjTranspose, Matrix.sub_mulVec, Matrix.smul_mulVec,
              sub_eq_zero]
            symm; simpa [hv0] using hbot
          exact Matrix.exists_mulVec_eq_zero_iff.mpr (Matrix.det_transpose (θ • BtC - BC) ▸
            Matrix.exists_mulVec_eq_zero_iff.mp ⟨w0, hw0, hbot0⟩)
        · refine ⟨v0, hv0, ?_⟩
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero]
          symm; simpa [hψt0, hψ0] using htop
      rcases hex_ker with ⟨v, hv, hkv⟩
      exact ⟨v, hv, by rw [hkv, hψθ, zero_mul, zero_smul, Matrix.mulVec_zero]⟩
    · have hw_eq : ((ψ : ℂ) - θ * (ψtilde : ℂ)) • w0 = (θ • BtC - BC) *ᵥ v0 := by
        ext l; have hl := congrFun htop l
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.sub_mulVec,
          Matrix.smul_mulVec, Pi.sub_apply] at hl ⊢; linear_combination hl
      have hv : v0 ≠ 0 := fun hv0 ↦ hz (by
        rw [hv0, Matrix.mulVec_zero] at hw_eq
        rw [← hz_elim, hv0, (smul_eq_zero.mp hw_eq).resolve_left hψθ]; ext (l | l) <;> rfl)
      have hb1 : (BCᴴ - θ • BtCᴴ) *ᵥ w0 = (1 - θ) • (EC *ᵥ v0) := by
        ext l; have hl := congrFun hbot l
        simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.add_apply,
          Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hl ⊢; linear_combination hl
      exact ⟨v0, hv, by rw [← hw_eq, Matrix.mulVec_smul, hb1, smul_smul]⟩
  rcases hex_v with ⟨v, hv, hbot_mul⟩
  let uB := BC *ᵥ v; let uBt := BtC *ᵥ v
  let a : ℝ := complexL2NormSq uBt + ψtilde * ‖v (lastTimeIdx Lhat)‖ ^ 2
  let b : ℝ := 2 * (star uB ⬝ᵥ uBt).re + (ψ + ψtilde) * ‖v (lastTimeIdx Lhat)‖ ^ 2
  let c : ℝ := complexL2NormSq uB + ψ * ‖v (lastTimeIdx Lhat)‖ ^ 2
  have ha_pos : 0 < a := denom_pos_of_isUnit_terminalBlocks hAtilde hψtilde hv
  have hsum : star uB ⬝ᵥ uBt + star uBt ⬝ᵥ uB = 2 * ((star uB ⬝ᵥ uBt).re : ℂ) := by
    rw [show star uBt ⬝ᵥ uB = star (star uB ⬝ᵥ uBt) by simp [dotProduct, mul_comm]]
    apply Complex.ext <;> simp; ring
  have hquad : (a : ℂ) * θ ^ 2 - (b : ℂ) * θ + (c : ℂ) = 0 := by
    have hd := congrArg (star v ⬝ᵥ ·) hbot_mul
    have hB1 : star v ⬝ᵥ (BCᴴ *ᵥ (θ • uBt - uB)) = star uB ⬝ᵥ (θ • uBt - uB) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
    have hBt1 : star v ⬝ᵥ (BtCᴴ *ᵥ (θ • uBt - uB)) = star uBt ⬝ᵥ (θ • uBt - uB) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
    rw [show (θ • BtC - BC) *ᵥ v = θ • uBt - uB by rw [Matrix.sub_mulVec, Matrix.smul_mulVec],
      Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, hB1,
      hBt1, dotProduct_smul, smul_eq_mul, star_dotProduct_lastDiagUnit_ofReal] at hd
    simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul,
      star_dotProduct_self_eq_complexL2NormSq] at hd
    dsimp [a, b, c]; push_cast at hd ⊢; linear_combination -hd + θ * hsum
  have habc : a - b + c = complexL2NormSq ((BC - BtC) *ᵥ v) := by
    have hsub : (complexL2NormSq ((BC - BtC) *ᵥ v) : ℂ) = (complexL2NormSq uB : ℂ) -
        (star uB ⬝ᵥ uBt + star uBt ⬝ᵥ uB) + (complexL2NormSq uBt : ℂ) := by
      rw [Matrix.sub_mulVec, ← star_dotProduct_self_eq_complexL2NormSq,
        ← star_dotProduct_self_eq_complexL2NormSq uB,
        ← star_dotProduct_self_eq_complexL2NormSq uBt]
      simp only [star_sub, dotProduct_sub, sub_dotProduct]; ring
    rw [hsum] at hsub; have hre := congrArg Complex.re hsub
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
    dsimp [a, b, c]; linarith
  have hnorm := habc ▸ norm_one_sub_sq_of_complex_quadratic ha_pos.ne' him hquad
  have hden_eq : star v ⬝ᵥ (M2 *ᵥ v) = (a : ℂ) := by
    dsimp [M2]; rw [map_ofReal_add, map_ofReal_smul, Matrix.add_mulVec, dotProduct_add,
      star_dotProduct_gram_ofReal, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      star_dotProduct_lastDiagUnit_ofReal]; dsimp [a, uBt]; push_cast; ring
  have hnum_eq : star v ⬝ᵥ (M1 *ᵥ v) = (complexL2NormSq ((BC - BtC) *ᵥ v) : ℂ) := by
    dsimp [M1]; rw [star_dotProduct_gram_ofReal, map_ofReal_sub]
  refine ⟨v, hv, by rw [hden_eq, Complex.ofReal_re]; exact ha_pos, ?_, ?_⟩
  · rw [hnum_eq, hden_eq, ← Complex.ofReal_div, ← hnorm]; push_cast; rfl
  · rw [hnum_eq, hden_eq, Complex.ofReal_re, Complex.ofReal_re]; exact hnorm

private lemma complexL2NormSq_subdiagNeg_mulVec (Lhat : ℕ) [NeZero Lhat] (v : Fin Lhat → ℂ) :
    complexL2NormSq
      (((subdiagNeg Lhat : Matrix (Fin Lhat) (Fin Lhat) ℝ).map Complex.ofReal) *ᵥ v) =
      complexL2NormSq v - ‖v (lastTimeIdx Lhat)‖ ^ 2 := by
  have hgram := congrArg Complex.re (star_dotProduct_gram_ofReal (subdiagNeg Lhat) v)
  rw [Complex.ofReal_re] at hgram; rw [← hgram]
  have hmat : (subdiagNeg Lhat : Matrix (Fin Lhat) (Fin Lhat) ℝ)ᵀ * subdiagNeg Lhat =
      1 - lastDiagUnit Lhat := by
    ext i j; rw [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, lastDiagUnit_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hlt : (i : ℕ) + 1 < Lhat
      · have hlast : i ≠ lastTimeIdx Lhat := fun h ↦ by
          have hv := congrArg Fin.val h; rw [val_lastTimeIdx] at hv; omega
        rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, hlt⟩]
        · simp [hlast]
        · intro k _ hk; simp [show (k : ℕ) ≠ (i : ℕ) + 1 from fun h ↦ hk (Fin.ext h)]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      · have hlast : i = lastTimeIdx Lhat :=
          Fin.ext (by rw [val_lastTimeIdx]; have := i.isLt; omega)
        have hne : ∀ k : Fin Lhat, (k : ℕ) ≠ (i : ℕ) + 1 := fun k ↦ by have := k.isLt; omega
        rw [Finset.sum_eq_zero fun k _ ↦ by simp [hne k]]; simp [hlast]
    · rw [Finset.sum_eq_zero fun k _ ↦ by
        by_cases hki : (k : ℕ) = (i : ℕ) + 1
        · simp [show (k : ℕ) ≠ (j : ℕ) + 1 from fun h ↦ hij (Fin.ext (by omega))]
        · simp [hki]]
      simp [hij, show ¬ (i = lastTimeIdx Lhat ∧ j = lastTimeIdx Lhat) from
        fun ⟨h1, h2⟩ ↦ hij (h1.trans h2.symm)]
  rw [hmat, map_ofReal_sub, map_ofReal_one, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
    star_dotProduct_self_eq_complexL2NormSq, star_dotProduct_lastDiagUnit_ofReal,
    Complex.sub_re, Complex.ofReal_re, ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma complexL2NormSq_bidiagSub_ge (Lhat : ℕ) [NeZero Lhat] {φtilde : ℝ}
    (hφ0 : 0 ≤ φtilde) (hφ1 : φtilde < 1) (v : Fin Lhat → ℂ) :
    (1 - φtilde) ^ 2 * complexL2NormSq v ≤
      complexL2NormSq (((bidiagSub Lhat φtilde).map Complex.ofReal) *ᵥ v) := by
  let w := ((subdiagNeg Lhat : Matrix (Fin Lhat) (Fin Lhat) ℝ).map Complex.ofReal) *ᵥ v
  rw [bidiagSub_def, map_ofReal_add, map_ofReal_one, map_ofReal_smul, Matrix.add_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec]
  have hpt : ∀ i : Fin Lhat, (1 - φtilde) * ‖v i‖ ^ 2 - φtilde * (1 - φtilde) * ‖w i‖ ^ 2 ≤
      ‖v i + (φtilde : ℂ) * w i‖ ^ 2 := fun i ↦ by
    have h1 := norm_add_le (v i + (φtilde : ℂ) * w i) (-(φtilde : ℂ) * w i)
    have h2 := norm_add_le (-(v i)) (v i + (φtilde : ℂ) * w i)
    rw [show (v i + (φtilde : ℂ) * w i) + (-(φtilde : ℂ) * w i) = v i by ring, neg_mul,
      norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hφ0] at h1
    rw [show -(v i) + (v i + (φtilde : ℂ) * w i) = (φtilde : ℂ) * w i by ring, norm_neg,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hφ0] at h2
    have hsq : (‖v i‖ - φtilde * ‖w i‖) ^ 2 ≤ ‖v i + (φtilde : ℂ) * w i‖ ^ 2 := by
      by_cases hnn : 0 ≤ ‖v i‖ - φtilde * ‖w i‖ <;>
        nlinarith [norm_nonneg (v i + (φtilde : ℂ) * w i)]
    linarith [show (‖v i‖ - φtilde * ‖w i‖) ^ 2 -
      ((1 - φtilde) * ‖v i‖ ^ 2 - φtilde * (1 - φtilde) * ‖w i‖ ^ 2) =
      φtilde * (‖v i‖ - ‖w i‖) ^ 2 by ring, mul_nonneg hφ0 (sq_nonneg (‖v i‖ - ‖w i‖))]
  have hsum : (1 - φtilde) * complexL2NormSq v - φtilde * (1 - φtilde) * complexL2NormSq w ≤
      complexL2NormSq (v + (φtilde : ℂ) • w) := by
    simpa [complexL2NormSq, Finset.sum_sub_distrib, Finset.mul_sum] using
      Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
  have hSw_le : complexL2NormSq w ≤ complexL2NormSq v := by
    dsimp [w]; rw [complexL2NormSq_subdiagNeg_mulVec]; linarith [sq_nonneg ‖v (lastTimeIdx Lhat)‖]
  linarith [show (1 - φtilde) * complexL2NormSq v - φtilde * (1 - φtilde) * complexL2NormSq w -
    (1 - φtilde) ^ 2 * complexL2NormSq v =
    φtilde * (1 - φtilde) * (complexL2NormSq v - complexL2NormSq w) by ring,
    mul_nonneg (mul_nonneg hφ0 (by linarith : 0 ≤ 1 - φtilde)) (sub_nonneg.mpr hSw_le)]

/-- **Equation (6.6)** (`\label{eq:proof-tc:proof-tc:complex}`, `src/proof-tc/proof-tc.tex:57`):
every non-real eigenvalue `μ` (`μ.im ≠ 0`) of `terminalModalIterMatrix Lhat φtilde ψtilde φ ψ`
with `0 ≤ φ̃ < 1` and `0 ≤ ψ̃` satisfies `‖μ‖ ≤ |φ - φ̃| / (1 - φ̃)`. -/
theorem norm_nonreal_eigenvalue_terminalModalIterMatrix_le (Lhat : ℕ) [NeZero Lhat]
    {φ ψ φtilde ψtilde : ℝ} (hφ0 : 0 ≤ φtilde) (hφ1 : φtilde < 1) (hψ0 : 0 ≤ ψtilde) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((terminalModalIterMatrix Lhat φtilde ψtilde φ ψ).map Complex.ofReal))
    (him : μ.im ≠ 0) : ‖μ‖ ≤ |φ - φtilde| / (1 - φtilde) := by
  let θ : ℂ := 1 - μ
  have hθ_im : θ.im ≠ 0 := by simp [θ, him]
  have hθ_mem : θ ∈ spectrum ℂ ((terminalPencilMatrix Lhat (bidiagSub Lhat φtilde)
      (bidiagSub Lhat φ) ψtilde ψ).map Complex.ofReal) := by
    rw [spectrum.mem_iff] at hμ ⊢
    rw [show algebraMap ℂ (Matrix (Fin Lhat ⊕ Fin Lhat) (Fin Lhat ⊕ Fin Lhat) ℂ) θ -
        (terminalPencilMatrix Lhat (bidiagSub Lhat φtilde)
          (bidiagSub Lhat φ) ψtilde ψ).map Complex.ofReal =
        -(algebraMap ℂ (Matrix (Fin Lhat ⊕ Fin Lhat) (Fin Lhat ⊕ Fin Lhat) ℂ) μ -
          (terminalModalIterMatrix Lhat φtilde ψtilde φ ψ).map Complex.ofReal) by
      rw [terminalModalIterMatrix_eq_one_sub_terminalPencilMatrix, map_ofReal_sub, map_ofReal_one]
      ext; simp [θ, Algebra.algebraMap_eq_smul_one]; ring, IsUnit.neg_iff]
    exact hμ
  have hAtilde : IsUnit (Matrix.fromBlocks (bidiagSub Lhat φtilde) (ψtilde • 1)
      (-lastDiagUnit Lhat) (bidiagSub Lhat φtilde)ᵀ) := by
    rw [← terminalModalMatrix_def]; exact isUnit_terminalModalMatrix Lhat φtilde hψ0
  rcases lemma6_1_nonreal_eigenvalue_norm_sub_one_sq Lhat (bidiagSub Lhat φ)
      (bidiagSub Lhat φtilde) ψ ψtilde hAtilde hψ0 hθ_mem hθ_im with ⟨v, _, hden_pos, _, hsq⟩
  set num : ℝ := (star v ⬝ᵥ ((((bidiagSub Lhat φ - bidiagSub Lhat φtilde)ᵀ *
      (bidiagSub Lhat φ - bidiagSub Lhat φtilde)).map Complex.ofReal) *ᵥ v)).re
  set den : ℝ := (star v ⬝ᵥ (((((bidiagSub Lhat φtilde)ᵀ * bidiagSub Lhat φtilde) +
      ψtilde • lastDiagUnit Lhat).map Complex.ofReal) *ᵥ v)).re
  rw [show 1 - θ = μ by simp [θ]] at hsq
  have hnum_ub : num ≤ (φ - φtilde) ^ 2 * complexL2NormSq v := by
    dsimp [num]; rw [star_dotProduct_gram_ofReal, Complex.ofReal_re,
      show bidiagSub Lhat φ - bidiagSub Lhat φtilde = (φ - φtilde) • subdiagNeg Lhat by
        rw [bidiagSub_def, bidiagSub_def, sub_smul]; abel, map_ofReal_smul, Matrix.smul_mulVec]
    have h1 : complexL2NormSq (((φ - φtilde : ℝ) : ℂ) •
        (((subdiagNeg Lhat : Matrix (Fin Lhat) (Fin Lhat) ℝ).map Complex.ofReal) *ᵥ v)) =
        (φ - φtilde) ^ 2 * complexL2NormSq
          (((subdiagNeg Lhat : Matrix (Fin Lhat) (Fin Lhat) ℝ).map Complex.ofReal) *ᵥ v) := by
      rw [complexL2NormSq, complexL2NormSq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
          sq_abs]
    rw [h1, complexL2NormSq_subdiagNeg_mulVec]
    nlinarith [sq_nonneg (φ - φtilde), sq_nonneg ‖v (lastTimeIdx Lhat)‖]
  have hden_lb : (1 - φtilde) ^ 2 * complexL2NormSq v ≤ den := by
    dsimp [den]; rw [map_ofReal_add, map_ofReal_smul, Matrix.add_mulVec, dotProduct_add,
      star_dotProduct_gram_ofReal, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      star_dotProduct_lastDiagUnit_ofReal, Complex.add_re, Complex.ofReal_re]
    have hextra : 0 ≤ ((ψtilde : ℂ) * (‖v (lastTimeIdx Lhat)‖ ^ 2 : ℂ)).re := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
      exact mul_nonneg hψ0 (sq_nonneg _)
    linarith [complexL2NormSq_bidiagSub_ge Lhat hφ0 hφ1 v]
  have h1φ_pos : 0 < 1 - φtilde := by linarith
  have hsq_ub : ‖μ‖ ^ 2 ≤ (|φ - φtilde| / (1 - φtilde)) ^ 2 := by
    rw [hsq, div_pow, sq_abs, div_le_div_iff₀ hden_pos (sq_pos_of_pos h1φ_pos)]
    nlinarith [sq_nonneg (1 - φtilde), sq_nonneg (φ - φtilde)]
  exact (abs_le_of_sq_le_sq' hsq_ub (div_nonneg (abs_nonneg _) h1φ_pos.le)).2

/-- **Erratum 4 counterexample (Lemma 6.1 transpose in Eq. (6.2))**: for `L̂ = 2`, `φ = 1/4`,
`φ̃ = 1/2`, `ψ = 10`, `ψ̃ = 10`, `IsAdmissibleModalPair` holds and a non-real eigenvalue `θ` has
`‖1 - θ‖ ^ 2 = 5 / 108`, whereas for every `v : Fin 2 → ℂ`, the printed Rayleigh quotient in
Eq. (6.2) has real part `≤ 1 / 176 < 5 / 108`. -/
theorem erratum4_lemma6_1_transpose_counterexample :
    let B : Matrix (Fin 2) (Fin 2) ℝ := bidiagSub 2 (1 / 4 : ℝ)
    let Btilde : Matrix (Fin 2) (Fin 2) ℝ := bidiagSub 2 (1 / 2 : ℝ)
    let Q1 := ((B - Btilde) * (B - Btilde)ᵀ).map Complex.ofReal
    let Q2 := (Btilde * Btildeᵀ + (10 : ℝ) • lastDiagUnit 2).map Complex.ofReal
    IsAdmissibleModalPair (1 / 4) 10 (1 / 2) 10 ∧
      IsUnit (Matrix.fromBlocks Btilde ((10 : ℝ) • 1) (-lastDiagUnit 2) Btildeᵀ) ∧
      ∃ θ ∈ spectrum ℂ ((terminalPencilMatrix 2 Btilde B 10 10).map Complex.ofReal),
        θ.im ≠ 0 ∧ ‖1 - θ‖ ^ 2 = 5 / 108 ∧
        ∀ v : Fin 2 → ℂ,
          (star v ⬝ᵥ (Q1 *ᵥ v)).re / (star v ⬝ᵥ (Q2 *ᵥ v)).re ≤ 1 / 176 ∧
          (‖1 - θ‖ ^ 2 : ℂ) ≠ (star v ⬝ᵥ (Q1 *ᵥ v)) / (star v ⬝ᵥ (Q2 *ᵥ v)) := by
  intro B Btilde Q1 Q2
  have hadm : IsAdmissibleModalPair (1 / 4) 10 (1 / 2) 10 := by
    rw [isAdmissibleModalPair_iff]; norm_num
  set Atilde := Matrix.fromBlocks Btilde ((10 : ℝ) • 1) (-lastDiagUnit 2) Btildeᵀ
  have hAtilde : IsUnit Atilde := by
    dsimp [Atilde]; rw [← terminalModalMatrix_def]
    exact isUnit_terminalModalMatrix 2 (1 / 2) (by norm_num)
  have hlast2 : lastTimeIdx 2 = (1 : Fin 2) := Fin.ext (by simp [val_lastTimeIdx])
  refine ⟨hadm, hAtilde, ?_⟩
  let θ : ℂ := ((49 : ℝ) : ℂ) / 54 + ((Real.sqrt 110 / 54 : ℝ) : ℂ) * Complex.I
  have him : θ.im ≠ 0 := by
    rw [show θ.im = Real.sqrt 110 / 54 by simp [θ]]
    exact div_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' (by norm_num)
  have hθ_quad : (108 : ℂ) * θ ^ 2 - (196 : ℂ) * θ + (93 : ℂ) = 0 := by
    have hsq110 : ((Real.sqrt 110 : ℂ)) ^ 2 = 110 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    dsimp [θ]; push_cast
    linear_combination (1 / 27 : ℂ) * Complex.I_sq * ((Real.sqrt 110 : ℂ)) ^ 2 +
      (-1 / 27 : ℂ) * hsq110
  have hθ_norm : ‖1 - θ‖ ^ 2 = 5 / 108 := by
    have h := norm_one_sub_sq_of_complex_quadratic (a := 108) (b := 196) (c := 93)
      (by norm_num) him (by simpa using hθ_quad)
    norm_num at h; exact h
  have hθ_mem : θ ∈ spectrum ℂ ((terminalPencilMatrix 2 Btilde B 10 10).map Complex.ofReal) := by
    let z : Fin 2 ⊕ Fin 2 → ℂ := Sum.elim ![5 * θ - 5 / 2, 1 - θ] ![1 / 4 - θ / 2, 1 - θ]
    have hz : z ≠ 0 := fun h0 ↦ him <| by
      simpa [z] using congrArg Complex.im (congrFun h0 (Sum.inl 1))
    let A := Matrix.fromBlocks B ((10 : ℝ) • 1) (-lastDiagUnit 2) Bᵀ
    have hAz : (A.map Complex.ofReal) *ᵥ z = θ • ((Atilde.map Complex.ofReal) *ᵥ z) := by
      dsimp [A, Atilde, z]
      rw [map_ofReal_fromBlocks, map_ofReal_fromBlocks, Matrix.fromBlocks_mulVec,
        Matrix.fromBlocks_mulVec, map_ofReal_smul, map_ofReal_one, map_ofReal_neg]
      ext (i | i) <;> fin_cases i
      · simp [B, Btilde, Matrix.mulVec, dotProduct, Fin.sum_univ_two, bidiagSub_apply]; ring
      · simp [B, Btilde, Matrix.mulVec, dotProduct, Fin.sum_univ_two, bidiagSub_apply]
        linear_combination (1 / 8 : ℂ) * hθ_quad
      · simp [B, Btilde, Matrix.mulVec, dotProduct, Fin.sum_univ_two, bidiagSub_apply,
          lastDiagUnit_apply, hlast2]; ring
      · simp [B, Btilde, Matrix.mulVec, dotProduct, Fin.sum_univ_two, bidiagSub_apply,
          lastDiagUnit_apply, hlast2]
    refine mem_spectrum_of_mulVec_eq_smul hz ?_
    rw [terminalPencilMatrix_def, map_ofReal_mul, ← Matrix.mulVec_mulVec, hAz, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, ← map_ofReal_mul,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hAtilde), map_ofReal_one,
      Matrix.one_mulVec]
  refine ⟨θ, hθ_mem, him, hθ_norm, fun v ↦ ?_⟩
  have hnum : star v ⬝ᵥ (Q1 *ᵥ v) = (((1 / 16 : ℝ) * ‖v 1‖ ^ 2 : ℝ) : ℂ) := by
    dsimp [Q1]; rw [show (B - Btilde) * (B - Btilde)ᵀ = (B - Btilde)ᵀᵀ * (B - Btilde)ᵀ by
      rw [Matrix.transpose_transpose], star_dotProduct_gram_ofReal]
    have hw : (((B - Btilde)ᵀ).map Complex.ofReal *ᵥ v) = ![((1 / 4 : ℝ) : ℂ) * v 1, 0] := by
      ext i; fin_cases i
      · simp only [B, Btilde, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
          Matrix.transpose_apply, Matrix.sub_apply, bidiagSub_apply]; dsimp; norm_num
      · simp [B, Btilde, Matrix.mulVec, dotProduct, Fin.sum_univ_two, bidiagSub_apply]
    rw [hw, complexL2NormSq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_mul,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rw [show ‖((1 / 4 : ℝ) : ℂ)‖ = 1 / 4 by norm_num]; push_cast; ring
  have hden : star v ⬝ᵥ (Q2 *ᵥ v) = ((‖v 0 - ((1 / 2 : ℝ) : ℂ) * v 1‖ ^ 2 +
      11 * ‖v 1‖ ^ 2 : ℝ) : ℂ) := by
    dsimp [Q2]; rw [show Btilde * Btildeᵀ = Btildeᵀᵀ * Btildeᵀ by rw [Matrix.transpose_transpose],
      map_ofReal_add, map_ofReal_smul, Matrix.add_mulVec, dotProduct_add,
      star_dotProduct_gram_ofReal, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      star_dotProduct_lastDiagUnit_ofReal]
    have hw : ((Btildeᵀ).map Complex.ofReal *ᵥ v) = ![v 0 - ((1 / 2 : ℝ) : ℂ) * v 1, v 1] := by
      ext i; fin_cases i
      · simp [Btilde, Matrix.mulVec, dotProduct, Fin.sum_univ_two, bidiagSub_apply]; ring
      · simp [Btilde, Matrix.mulVec, dotProduct, Fin.sum_univ_two, bidiagSub_apply]
    rw [hw, hlast2, complexL2NormSq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast; ring
  let numR : ℝ := (1 / 16 : ℝ) * ‖v 1‖ ^ 2
  let denR : ℝ := ‖v 0 - ((1 / 2 : ℝ) : ℂ) * v 1‖ ^ 2 + 11 * ‖v 1‖ ^ 2
  have hrat_r : numR / denR ≤ 1 / 176 := by
    dsimp [numR, denR]; by_cases hv1 : v 1 = 0
    · simp [hv1]
    · have hv1_pos : 0 < ‖v 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv1)
      rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg ‖v 0 - ((1 / 2 : ℝ) : ℂ) * v 1‖]
  refine ⟨by rw [hnum, hden, Complex.ofReal_re, Complex.ofReal_re]; exact hrat_r, fun heq ↦ ?_⟩
  rw [hnum, hden] at heq; change (‖1 - θ‖ ^ 2 : ℂ) = (numR : ℂ) / (denR : ℂ) at heq
  have hre := congrArg Complex.re (heq.trans (Complex.ofReal_div numR denR).symm)
  rw [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_re] at hre
  linarith [hθ_norm, hrat_r]

/-! ### Section 6.2: Real eigenvalues, `f_{L̂}`, `f_∞`, Bolzano root sandwich, and quadratics -/

/-- Geometric ratio `r(x) := φ̃ + (φ - φ̃) / x` in `f_{L̂}` and `f_∞` (Eqs. (6.9), (6.13)). -/
noncomputable def terminalGeomRatio (φ φtilde x : ℝ) : ℝ := φtilde + (φ - φtilde) / x
@[simp] theorem terminalGeomRatio_apply (φ φtilde x : ℝ) :
    terminalGeomRatio φ φtilde x = φtilde + (φ - φtilde) / x := by rfl

/-- Finite-horizon scalar function `f_{L̂}(x)` from Equation (6.9). -/
noncomputable def terminalFiniteF (Lhat : ℕ) (φ ψ φtilde ψtilde x : ℝ) : ℝ :=
  (ψtilde - ψ) /
    (ψtilde + 1 / (∑ l ∈ Finset.range Lhat, (terminalGeomRatio φ φtilde x) ^ (2 * l))) - x
theorem terminalFiniteF_def (Lhat : ℕ) (φ ψ φtilde ψtilde x : ℝ) :
    terminalFiniteF Lhat φ ψ φtilde ψtilde x =
      (ψtilde - ψ) /
        (ψtilde + 1 / (∑ l ∈ Finset.range Lhat, (terminalGeomRatio φ φtilde x) ^ (2 * l))) -
        x := by rfl

/-- Affine comparison function `g(x) := (ψ̃ - ψ) / ψ̃ - x` (`src/proof-tc/proof-tc.tex:74`). -/
noncomputable def terminalUpperG (ψ ψtilde x : ℝ) : ℝ := (ψtilde - ψ) / ψtilde - x
@[simp] theorem terminalUpperG_apply (ψ ψtilde x : ℝ) :
    terminalUpperG ψ ψtilde x = (ψtilde - ψ) / ψtilde - x := by rfl

/-- Infinite-horizon scalar function `f_∞(x)` from Theorem 3.8 and Equation (6.13)
(`src/proof-tc/proof-tc.tex:88-90`), continuously extended at `x = 0` and evaluating the
divergent-series branch `1 ≤ |φ̃ + (φ - φ̃) / x|` to `(ψ̃ - ψ) / ψ̃ - x`. -/
noncomputable def terminalInfF (φ ψ φtilde ψtilde x : ℝ) : ℝ :=
  if x = 0 then
    if φ = φtilde then (ψtilde - ψ) / (ψtilde + (1 - φtilde ^ 2)) else (ψtilde - ψ) / ψtilde
  else if |terminalGeomRatio φ φtilde x| < 1 then
    (ψtilde - ψ) / (ψtilde + (1 - (terminalGeomRatio φ φtilde x) ^ 2)) - x
  else (ψtilde - ψ) / ψtilde - x
theorem terminalInfF_def (φ ψ φtilde ψtilde x : ℝ) :
    terminalInfF φ ψ φtilde ψtilde x =
      if x = 0 then
        if φ = φtilde then (ψtilde - ψ) / (ψtilde + (1 - φtilde ^ 2)) else (ψtilde - ψ) / ψtilde
      else if |terminalGeomRatio φ φtilde x| < 1 then
        (ψtilde - ψ) / (ψtilde + (1 - (terminalGeomRatio φ φtilde x) ^ 2)) - x
      else (ψtilde - ψ) / ψtilde - x := by rfl

/-- Convergent-branch quadratic polynomial characterizing roots of `f_∞` with
`|φ̃ + (φ - φ̃) / x| < 1` (`src/proof-tc/proof-tc.tex:90`). -/
def terminalQuadratic (φ ψ φtilde ψtilde x : ℝ) : ℝ :=
  (ψtilde + 1 - φtilde ^ 2) * x ^ 2 - ((ψtilde - ψ) + 2 * φtilde * (φ - φtilde)) * x -
    (φ - φtilde) ^ 2
@[simp] theorem terminalQuadratic_apply (φ ψ φtilde ψtilde x : ℝ) :
    terminalQuadratic φ ψ φtilde ψtilde x =
      (ψtilde + 1 - φtilde ^ 2) * x ^ 2 - ((ψtilde - ψ) + 2 * φtilde * (φ - φtilde)) * x -
        (φ - φtilde) ^ 2 := by rfl

/-- Largest root magnitude `|x*|` among all real roots of `f_∞(x) = 0` (Theorem 3.8). -/
noncomputable def terminalLargestRootMag (φ ψ φtilde ψtilde : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x : ℝ, terminalInfF φ ψ φtilde ψtilde x = 0 ∧ r = |x|}
theorem terminalLargestRootMag_def (φ ψ φtilde ψtilde : ℝ) :
    terminalLargestRootMag φ ψ φtilde ψtilde =
      sSup {r : ℝ | ∃ x : ℝ, terminalInfF φ ψ φtilde ψtilde x = 0 ∧ r = |x|} := by rfl

private lemma exists_real_eigenvector_of_mem_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} {x : ℝ} (hx : (x : ℂ) ∈ spectrum ℂ (S.map Complex.ofReal)) :
    ∃ z : ι → ℝ, z ≠ 0 ∧ S *ᵥ z = x • z := by
  rw [spectrum.mem_iff] at hx
  have hnu : ¬ IsUnit (x • (1 : Matrix ι ι ℝ) - S) := fun hu ↦ hx <| by
    rw [Algebra.algebraMap_eq_smul_one, ← map_ofReal_one, ← map_ofReal_smul, ← map_ofReal_sub,
      Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact fun h0 ↦ Matrix.exists_mulVec_eq_zero_iff.mpr h0 |> fun ⟨z, hz, hMz⟩ ↦
      hz (eq_zero_of_isUnit_map_ofReal_mulVec hu hMz)
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hnu
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hnu with ⟨z, hz, hMz⟩
  exact ⟨z, hz, (sub_eq_zero.mp (by
    simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hMz)).symm⟩
private lemma geom_even_sum_ge_one (Lhat : ℕ) [NeZero Lhat] (r : ℝ) :
    1 ≤ ∑ l ∈ Finset.range Lhat, r ^ (2 * l) := by
  simpa using Finset.single_le_sum (f := fun l : ℕ ↦ r ^ (2 * l))
    (fun l _ ↦ by rw [mul_comm, pow_mul]; exact sq_nonneg (r ^ l))
    (Finset.mem_range.mpr (NeZero.pos Lhat))
private lemma bidiagSub_transpose_mulVec_apply (Lhat : ℕ) (φ' : ℝ) (w : Fin Lhat → ℝ)
    (l : Fin Lhat) : ((bidiagSub Lhat φ')ᵀ *ᵥ w) l =
      w l - if h : (l : ℕ) + 1 < Lhat then φ' * w ⟨(l : ℕ) + 1, h⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, bidiagSub_apply, add_mul,
    ite_mul, one_mul, zero_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  by_cases hl : (l : ℕ) + 1 < Lhat
  · simp only [hl, ↓reduceDIte]; rw [Finset.sum_eq_single ⟨(l : ℕ) + 1, hl⟩]
    · simp; ring
    · intro j _ hj; simp [show (j : ℕ) ≠ (l : ℕ) + 1 from fun h ↦ hj (Fin.ext h)]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · simp only [hl, ↓reduceDIte, sub_zero]
    have hne : ∀ j : Fin Lhat, (j : ℕ) ≠ (l : ℕ) + 1 := fun j ↦ by have := j.isLt; omega
    rw [Finset.sum_eq_zero fun j _ ↦ by simp [hne j], add_zero]

/-- **Equations (6.7)–(6.9)** (`\label{eq:proof-tc:proof-tc:sumfrac}`,
`src/proof-tc/proof-tc.tex:63-73`): every real eigenvalue `x` of
`terminalModalIterMatrix Lhat φtilde ψtilde φ ψ` (`0 < ψ̃`) is either `0` or a root of
`terminalFiniteF Lhat φ ψ φtilde ψtilde x = 0`. -/
theorem real_eigenvalue_terminalModalIterMatrix_eq_zero_or_finiteF_eq_zero (Lhat : ℕ)
    [NeZero Lhat] {φ ψ φtilde ψtilde x : ℝ} (hψtilde : 0 < ψtilde)
    (hx_spec : (x : ℂ) ∈ spectrum ℂ
      ((terminalModalIterMatrix Lhat φtilde ψtilde φ ψ).map Complex.ofReal)) :
    x = 0 ∨ terminalFiniteF Lhat φ ψ φtilde ψtilde x = 0 := by
  by_cases hx : x = 0
  · exact Or.inl hx
  · right
    rcases exists_real_eigenvector_of_mem_spectrum hx_spec with ⟨z, hz, hSz⟩
    let θ : ℝ := 1 - x
    set Atilde := terminalModalMatrix Lhat φtilde ψtilde
    set A := terminalModalMatrix Lhat φ ψ
    have hdet : IsUnit Atilde.det :=
      (Matrix.isUnit_iff_isUnit_det Atilde).mp (isUnit_terminalModalMatrix Lhat φtilde hψtilde.le)
    have hAz : A *ᵥ z = θ • (Atilde *ᵥ z) := by
      rw [terminalModalIterMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec] at hSz
      have h1 : (Atilde⁻¹ * A) *ᵥ z = θ • z := by
        ext s; have hs := congrFun hSz s; simp [θ, Atilde, A] at hs ⊢; linarith
      simpa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet,
        Matrix.mulVec_smul] using congrArg (Atilde *ᵥ ·) h1
    let v : Fin Lhat → ℝ := z ∘ Sum.inl; let w : Fin Lhat → ℝ := z ∘ Sum.inr
    have hz_elim : Sum.elim v w = z := Sum.elim_comp_inl_inr z
    let B := bidiagSub Lhat φ; let Btilde := bidiagSub Lhat φtilde
    let E : Matrix (Fin Lhat) (Fin Lhat) ℝ := lastDiagUnit Lhat
    have hblocks : Sum.elim (B *ᵥ v + ψ • w) (-(E *ᵥ v) + Bᵀ *ᵥ w) =
        θ • Sum.elim (Btilde *ᵥ v + ψtilde • w) (-(E *ᵥ v) + Btildeᵀ *ᵥ w) := by
      have h1 := hAz; rw [← hz_elim] at h1; dsimp [A, Atilde] at h1
      rw [terminalModalMatrix_def, terminalModalMatrix_def, Matrix.fromBlocks_mulVec,
        Matrix.fromBlocks_mulVec] at h1
      simpa [B, Btilde, E, Matrix.smul_mulVec, Matrix.neg_mulVec] using h1
    have htop : B *ᵥ v + ψ • w = θ • (Btilde *ᵥ v + ψtilde • w) :=
      funext fun l ↦ congrFun hblocks (Sum.inl l)
    have hbot : -(E *ᵥ v) + Bᵀ *ᵥ w = θ • (-(E *ᵥ v) + Btildeᵀ *ᵥ w) :=
      funext fun l ↦ congrFun hblocks (Sum.inr l)
    have hEv_dot : v ⬝ᵥ (E *ᵥ v) = (v (lastTimeIdx Lhat)) ^ 2 := by
      rw [show E = lastDiagUnit Lhat from rfl, lastDiagUnit_mulVec, dotProduct_single, sq]
    have hdot_eq : x * (ψtilde * (w ⬝ᵥ w) + (v (lastTimeIdx Lhat)) ^ 2) =
        (ψtilde - ψ) * (w ⬝ᵥ w) := by
      have hd1 := congrArg (w ⬝ᵥ ·) htop; have hd2 := congrArg (v ⬝ᵥ ·) hbot
      have htr : ∀ M : Matrix (Fin Lhat) (Fin Lhat) ℝ, w ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (Mᵀ *ᵥ w) :=
        fun M ↦ by rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_add, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, htr B, htr Btilde] at hd1
      rw [dotProduct_add, dotProduct_neg, dotProduct_smul, dotProduct_add, dotProduct_neg,
        smul_eq_mul, hEv_dot] at hd2
      dsimp [θ] at hd1 hd2; nlinarith
    have hv_last : v (lastTimeIdx Lhat) = w (lastTimeIdx Lhat) := by
      have hl := congrFun hbot (lastTimeIdx Lhat)
      have hnlt : ¬ ((lastTimeIdx Lhat : ℕ) + 1 < Lhat) := by rw [val_lastTimeIdx]; omega
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, B, Btilde, E,
        bidiagSub_transpose_mulVec_apply, hnlt, ↓reduceDIte, sub_zero, lastDiagUnit_mulVec,
        Pi.single_eq_same, θ] at hl
      exact (sub_eq_zero.mp ((mul_eq_zero.mp (show x * (w (lastTimeIdx Lhat) -
        v (lastTimeIdx Lhat)) = 0 by linarith)).resolve_left hx)).symm
    let r : ℝ := terminalGeomRatio φ φtilde x
    have hxr : x * r = x * φtilde + (φ - φtilde) := by
      dsimp [r, terminalGeomRatio]; field_simp [hx]
    have hw_step : ∀ (l : Fin Lhat) (hl : (l : ℕ) + 1 < Lhat),
        w l = r * w ⟨(l : ℕ) + 1, hl⟩ := fun l hl ↦ by
      have hne_last : l ≠ lastTimeIdx Lhat := fun h ↦ by
        have hv := congrArg Fin.val h; rw [val_lastTimeIdx] at hv; omega
      have hbl := congrFun hbot l
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, B, Btilde, E,
        lastDiagUnit_mulVec, Pi.single_eq_of_ne hne_last, bidiagSub_transpose_mulVec_apply,
        hl, ↓reduceDIte, θ] at hbl
      have hmul : x * w l = (x * φtilde + (φ - φtilde)) * w ⟨(l : ℕ) + 1, hl⟩ := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp (show x * (w l - r * w ⟨(l : ℕ) + 1, hl⟩) = 0 by
        linear_combination hmul - hxr * w ⟨(l : ℕ) + 1, hl⟩)).resolve_left hx)
    have hw_pow : ∀ k : ℕ, ∀ l : Fin Lhat, (l : ℕ) + k = Lhat - 1 →
        w l = w (lastTimeIdx Lhat) * r ^ k := by
      intro k; induction k with
      | zero =>
        intro l hlk
        rw [show l = lastTimeIdx Lhat from Fin.ext (by rw [val_lastTimeIdx]; omega),
          pow_zero, mul_one]
      | succ k ih =>
        intro l hlk; have hlt : (l : ℕ) + 1 < Lhat := by have := NeZero.pos Lhat; omega
        rw [hw_step l hlt, ih ⟨(l : ℕ) + 1, hlt⟩ (by dsimp; omega)]; ring
    have hw_all : ∀ l : Fin Lhat, w l = w (lastTimeIdx Lhat) * r ^ (Lhat - 1 - (l : ℕ)) :=
      fun l ↦ hw_pow (Lhat - 1 - (l : ℕ)) l (by have := l.isLt; omega)
    have hw_last_ne : w (lastTimeIdx Lhat) ≠ 0 := fun hw0 ↦ by
      have hw_zero : w = 0 := funext fun l ↦ by rw [hw_all l, hw0, zero_mul]; rfl
      have hBdiff : B - θ • Btilde = x • bidiagSub Lhat r := by
        ext i j; simp only [B, Btilde, Matrix.sub_apply, Matrix.smul_apply, bidiagSub_apply,
          smul_eq_mul, θ]; split_ifs <;> linarith [hxr]
      have hBv : bidiagSub Lhat r *ᵥ v = 0 := by
        have h0 : (x • bidiagSub Lhat r) *ᵥ v = 0 := by
          rw [← hBdiff, Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero]
          simpa [hw_zero] using htop
        rw [Matrix.smul_mulVec] at h0; exact (smul_eq_zero.mp h0).resolve_left hx
      have hv_zero : v = 0 := by
        simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
          ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_bidiagSub Lhat r))] using
          congrArg ((bidiagSub Lhat r)⁻¹ *ᵥ ·) hBv
      exact hz (by rw [← hz_elim, hv_zero, hw_zero]; ext (l | l) <;> rfl)
    set SL : ℝ := ∑ k ∈ Finset.range Lhat, r ^ (2 * k)
    have hSL_pos : 0 < SL := lt_of_lt_of_le zero_lt_one (geom_even_sum_ge_one Lhat r)
    have hww : w ⬝ᵥ w = (w (lastTimeIdx Lhat)) ^ 2 * SL := by
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_bij (fun (l : Fin Lhat) _ ↦ Lhat - 1 - (l : ℕ))
        (fun l _ ↦ Finset.mem_range.mpr (by have := l.isLt; omega))
        (fun l₁ _ l₂ _ heq ↦ Fin.ext (by have := l₁.isLt; have := l₂.isLt; omega))
        (fun k hk ↦ ⟨⟨Lhat - 1 - k, by rw [Finset.mem_range] at hk; omega⟩,
          Finset.mem_univ _, by rw [Finset.mem_range] at hk; dsimp; omega⟩)
        fun l _ ↦ by rw [hw_all l]; ring
    rw [hww, hv_last] at hdot_eq
    have hlin : x * (ψtilde * SL + 1) = (ψtilde - ψ) * SL := by
      nlinarith [sq_pos_of_ne_zero hw_last_ne]
    rw [terminalFiniteF_def]; change (ψtilde - ψ) / (ψtilde + 1 / SL) - x = 0
    rw [sub_eq_zero, div_eq_iff (show (0 : ℝ) < ψtilde + 1 / SL by positivity).ne']
    exact (mul_left_inj' hSL_pos.ne').mp (by
      calc (ψtilde - ψ) * SL = x * (ψtilde * SL + 1) := hlin.symm
        _ = x * (ψtilde + 1 / SL) * SL := by field_simp [hSL_pos.ne'])

private lemma abs_lt_one_iff_sq_lt_one (r : ℝ) : |r| < 1 ↔ r ^ 2 < 1 :=
  ⟨fun h ↦ by have habs := abs_lt.mp h; nlinarith,
    fun h ↦ by rw [← sq_abs] at h; nlinarith [abs_nonneg r]⟩
private lemma terminalInfF_eq_max_of_ne_zero {φ ψ φtilde ψtilde x : ℝ} (hx : x ≠ 0) :
    terminalInfF φ ψ φtilde ψtilde x =
      (ψtilde - ψ) / (ψtilde + max 0 (1 - (terminalGeomRatio φ φtilde x) ^ 2)) - x := by
  rw [terminalInfF_def]; simp only [hx, ↓reduceIte]
  by_cases hr : |terminalGeomRatio φ φtilde x| < 1
  · simp only [hr, ↓reduceIte, max_eq_right (by linarith [(abs_lt_one_iff_sq_lt_one _).mp hr] :
      0 ≤ 1 - (terminalGeomRatio φ φtilde x) ^ 2)]
  · have hr2 : 1 ≤ (terminalGeomRatio φ φtilde x) ^ 2 := by
      by_contra hlt; exact hr ((abs_lt_one_iff_sq_lt_one _).mpr (not_le.mp hlt))
    simp only [hr, ↓reduceIte, max_eq_left (by linarith :
      1 - (terminalGeomRatio φ φtilde x) ^ 2 ≤ 0), add_zero]

/-- Summability characterization of the infinite geometric series in `f_∞(x)`. -/
theorem summable_terminalGeomRatio_even_pow_iff (φ φtilde x : ℝ) :
    Summable (fun l : ℕ ↦ (terminalGeomRatio φ φtilde x) ^ (2 * l)) ↔
      |terminalGeomRatio φ φtilde x| < 1 := by
  let r := terminalGeomRatio φ φtilde x
  rw [show (fun l : ℕ ↦ (terminalGeomRatio φ φtilde x) ^ (2 * l)) =
    fun l : ℕ ↦ (r ^ 2) ^ l by ext l; rw [pow_mul], abs_lt_one_iff_sq_lt_one]
  refine ⟨fun hs ↦ ?_, fun hr2 ↦ (hasSum_geometric_of_lt_one (sq_nonneg r) hr2).summable⟩
  by_contra hge
  have hle0 : (1 : ℝ) ≤ 0 := ge_of_tendsto hs.tendsto_atTop_zero
    (Filter.Eventually.of_forall fun l ↦ one_le_pow₀ (not_lt.mp hge))
  norm_num at hle0

/-- On the convergent-series domain (`x ≠ 0` and `|φ̃ + (φ - φ̃)/x| < 1`), `terminalInfF` agrees
with `(ψ̃ - ψ) / (ψ̃ + 1 / ∑'_{l=0}^∞ (φ̃ + (φ - φ̃)/x)^{2l}) - x` (Equation (6.13)). -/
theorem terminalInfF_eq_of_summable {φ ψ φtilde ψtilde x : ℝ} (hx : x ≠ 0)
    (hsum : Summable (fun l : ℕ ↦ (terminalGeomRatio φ φtilde x) ^ (2 * l))) :
    terminalInfF φ ψ φtilde ψtilde x =
      (ψtilde - ψ) /
        (ψtilde + 1 / (∑' l : ℕ, (terminalGeomRatio φ φtilde x) ^ (2 * l))) - x := by
  have hr := (summable_terminalGeomRatio_even_pow_iff φ φtilde x).mp hsum
  have hhas : HasSum (fun l : ℕ ↦ (terminalGeomRatio φ φtilde x) ^ (2 * l))
      (1 - (terminalGeomRatio φ φtilde x) ^ 2)⁻¹ := by
    simpa [pow_mul] using hasSum_geometric_of_lt_one (sq_nonneg _)
      ((abs_lt_one_iff_sq_lt_one _).mp hr)
  rw [terminalInfF_def]; simp only [hx, hr, ↓reduceIte, hhas.tsum_eq, one_div, inv_inv]

/-- Global continuity of `terminalInfF` on `ℝ` when `0 ≤ φ̃ < 1` and `0 < ψ̃`. -/
theorem continuous_terminalInfF {φ ψ φtilde ψtilde : ℝ}
    (hφ0 : 0 ≤ φtilde) (hφ1 : φtilde < 1) (hψ0 : 0 < ψtilde) :
    Continuous (terminalInfF φ ψ φtilde ψtilde) := by
  by_cases hφeq : φ = φtilde
  · rw [show terminalInfF φ ψ φtilde ψtilde =
        fun x ↦ (ψtilde - ψ) / (ψtilde + (1 - φtilde ^ 2)) - x by
      ext x; by_cases hx : x = 0
      · subst hx; simp [terminalInfF_def, hφeq]
      · have hr : |terminalGeomRatio φ φtilde x| < 1 := by
          simp [terminalGeomRatio, hφeq, abs_of_nonneg hφ0, hφ1]
        rw [terminalInfF_def]; simp only [hx, hr, ↓reduceIte]; simp [terminalGeomRatio, hφeq]]
    exact continuous_const.sub continuous_id
  · refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
    by_cases hx₀ : x₀ = 0
    · subst hx₀
      let δ : ℝ := |φ - φtilde| / (1 + |φtilde|)
      have hδ : 0 < δ := div_pos (abs_pos.mpr (sub_ne_zero.mpr hφeq)) (by positivity)
      refine (ContinuousAt.sub (f := fun _ : ℝ ↦ (ψtilde - ψ) / ψtilde)
          continuousAt_const continuousAt_id).congr
        (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ) fun x hx_ball ↦ ?_)
      by_cases hx : x = 0
      · subst hx; simp [terminalInfF_def, hφeq]
      · have habs_x : |x| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hx_ball
        have hmul : |x| * (1 + |φtilde|) < |φ - φtilde| := (lt_div_iff₀ (by positivity)).mp habs_x
        have hdiv_gt : 1 + |φtilde| < |(φ - φtilde) / x| := by
          rw [abs_div, lt_div_iff₀ (abs_pos.mpr hx)]; linarith
        have htri : |(φ - φtilde) / x| ≤ |terminalGeomRatio φ φtilde x| + |φtilde| := by
          simpa [terminalGeomRatio, abs_neg] using
            abs_add_le (terminalGeomRatio φ φtilde x) (-φtilde)
        have hnot_lt : ¬ |terminalGeomRatio φ φtilde x| < 1 := by linarith
        rw [terminalInfF_def]; simp only [hx, hnot_lt, ↓reduceIte]; rfl
    · have hr_cont : ContinuousAt (terminalGeomRatio φ φtilde) x₀ :=
        continuousAt_const.add (continuousAt_const.div continuousAt_id hx₀)
      have hd_cont : ContinuousAt
          (fun x ↦ ψtilde + max 0 (1 - (terminalGeomRatio φ φtilde x) ^ 2)) x₀ :=
        continuousAt_const.add (continuousAt_const.max (continuousAt_const.sub (hr_cont.pow 2)))
      have hden_ne : ψtilde + max 0 (1 - (terminalGeomRatio φ φtilde x₀) ^ 2) ≠ 0 := by
        linarith [le_max_left 0 (1 - (terminalGeomRatio φ φtilde x₀) ^ 2)]
      exact ((continuousAt_const.div hd_cont hden_ne).sub continuousAt_id).congr
        (Filter.eventually_of_mem (isOpen_ne.mem_nhds hx₀) fun _ hx ↦
          (terminalInfF_eq_max_of_ne_zero hx).symm)

private lemma max_one_sub_sq_le_inv_geom_even_sum (Lhat : ℕ) [NeZero Lhat] (r : ℝ) :
    max 0 (1 - r ^ 2) ≤ 1 / (∑ l ∈ Finset.range Lhat, r ^ (2 * l)) := by
  let SL := ∑ l ∈ Finset.range Lhat, r ^ (2 * l)
  have hSL_pos : 0 < SL := lt_of_lt_of_le zero_lt_one (geom_even_sum_ge_one Lhat r)
  refine max_le (by positivity) ((le_div_iff₀ hSL_pos).mpr ?_)
  have hgeom : SL * (1 - r ^ 2) = 1 - (r ^ 2) ^ Lhat := by
    rw [show SL = ∑ l ∈ Finset.range Lhat, (r ^ 2) ^ l from
      Finset.sum_congr rfl fun l _ ↦ by rw [pow_mul], geom_sum_mul_neg]
  linarith [pow_nonneg (sq_nonneg r) Lhat]

/-- **Equation (6.10) (positive branch `ψ ≤ ψ̃`)** (`src/proof-tc/proof-tc.tex:76`). -/
theorem terminalFiniteF_le_terminalInfF_le_terminalUpperG (Lhat : ℕ) [NeZero Lhat]
    (φ ψ φtilde ψtilde x : ℝ) (hψtilde : 0 < ψtilde) (hdiff : ψ ≤ ψtilde) (hx : x ≠ 0) :
    terminalFiniteF Lhat φ ψ φtilde ψtilde x ≤ terminalInfF φ ψ φtilde ψtilde x ∧
      terminalInfF φ ψ φtilde ψtilde x ≤ terminalUpperG ψ ψtilde x := by
  let dInf := max 0 (1 - (terminalGeomRatio φ φtilde x) ^ 2)
  let dL := 1 / (∑ l ∈ Finset.range Lhat, (terminalGeomRatio φ φtilde x) ^ (2 * l))
  have hd0 : 0 ≤ dInf := le_max_left 0 _
  have hdle : dInf ≤ dL := max_one_sub_sq_le_inv_geom_even_sum Lhat _
  have hnum : 0 ≤ ψtilde - ψ := sub_nonneg.mpr hdiff
  rw [terminalFiniteF_def, terminalInfF_eq_max_of_ne_zero hx, terminalUpperG_apply]
  change (ψtilde - ψ) / (ψtilde + dL) - x ≤ (ψtilde - ψ) / (ψtilde + dInf) - x ∧
    (ψtilde - ψ) / (ψtilde + dInf) - x ≤ (ψtilde - ψ) / ψtilde - x
  have h1 := div_le_div_of_nonneg_left hnum (by linarith)
    (by linarith : ψtilde + dInf ≤ ψtilde + dL)
  have h2 := div_le_div_of_nonneg_left hnum hψtilde (by linarith : ψtilde ≤ ψtilde + dInf)
  exact ⟨by linarith, by linarith⟩

/-- **Equation (6.10) (negative branch `ψ̃ ≤ ψ`)** (`src/proof-tc/proof-tc.tex:76`). -/
theorem terminalUpperG_le_terminalInfF_le_terminalFiniteF (Lhat : ℕ) [NeZero Lhat]
    (φ ψ φtilde ψtilde x : ℝ) (hψtilde : 0 < ψtilde) (hdiff : ψtilde ≤ ψ) (hx : x ≠ 0) :
    terminalUpperG ψ ψtilde x ≤ terminalInfF φ ψ φtilde ψtilde x ∧
      terminalInfF φ ψ φtilde ψtilde x ≤ terminalFiniteF Lhat φ ψ φtilde ψtilde x := by
  have hp := terminalFiniteF_le_terminalInfF_le_terminalUpperG Lhat φ (2 * ψtilde - ψ)
    φtilde ψtilde x hψtilde (by linarith) hx
  have e1 : terminalFiniteF Lhat φ (2 * ψtilde - ψ) φtilde ψtilde x =
      -terminalFiniteF Lhat φ ψ φtilde ψtilde x - 2 * x := by
    rw [terminalFiniteF_def, terminalFiniteF_def]; ring
  have e2 : terminalInfF φ (2 * ψtilde - ψ) φtilde ψtilde x =
      -terminalInfF φ ψ φtilde ψtilde x - 2 * x := by
    rw [terminalInfF_eq_max_of_ne_zero hx, terminalInfF_eq_max_of_ne_zero hx]; ring
  have e3 : terminalUpperG (2 * ψtilde - ψ) ψtilde x = -terminalUpperG ψ ψtilde x - 2 * x := by
    simp; ring
  exact ⟨by linarith [hp.2], by linarith [hp.1]⟩

/-- **Equations (6.11)–(6.12) (Bolzano root sandwich)** (`\label{eq:proof-tc:proof-tc:x12}`,
`src/proof-tc/proof-tc.tex:78-86`). -/
theorem exists_terminalInfF_root_of_terminalFiniteF_eq_zero (Lhat : ℕ) [NeZero Lhat]
    {φ ψ φtilde ψtilde x₁ : ℝ} (hφ0 : 0 ≤ φtilde) (hφ1 : φtilde < 1) (hψ0 : 0 < ψtilde)
    (hx₁ : x₁ ≠ 0) (hroot₁ : terminalFiniteF Lhat φ ψ φtilde ψtilde x₁ = 0) :
    let x₂ := (ψtilde - ψ) / ψtilde
    Real.sign x₁ = Real.sign x₂ ∧ |x₁| ≤ |x₂| ∧
      ∃ xStar ∈ Set.uIcc x₁ x₂, terminalInfF φ ψ φtilde ψtilde xStar = 0 ∧
        Real.sign xStar = Real.sign x₁ ∧ |x₁| ≤ |xStar| ∧ |xStar| ≤ |x₂| := by
  intro x₂
  let dL := 1 / (∑ l ∈ Finset.range Lhat, (terminalGeomRatio φ φtilde x₁) ^ (2 * l))
  have hdL_pos : 0 < dL :=
    div_pos zero_lt_one (lt_of_lt_of_le zero_lt_one (geom_even_sum_ge_one Lhat _))
  have hx₁_eq : x₁ = (ψtilde - ψ) / (ψtilde + dL) := by
    rw [terminalFiniteF_def] at hroot₁; exact (sub_eq_zero.mp hroot₁).symm
  have hdiff_ne : ψtilde - ψ ≠ 0 := fun h0 ↦ hx₁ (by rw [h0, zero_div] at hx₁_eq; exact hx₁_eq)
  have hx₂_ne : x₂ ≠ 0 := div_ne_zero hdiff_ne hψ0.ne'
  have hg_root : terminalUpperG ψ ψtilde x₂ = 0 := by simp [x₂]
  let t₁ := ψtilde / (ψtilde + dL)
  have ht₁_pos : 0 < t₁ := div_pos hψ0 (by linarith)
  have ht₁_le : t₁ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hx₁_scale : x₁ = t₁ * x₂ := by
    dsimp [t₁, x₂]; rw [hx₁_eq]; field_simp [hψ0.ne', (by linarith : ψtilde + dL ≠ 0)]
  have h0_mem : (0 : ℝ) ∈ Set.uIcc (terminalInfF φ ψ φtilde ψtilde x₁)
      (terminalInfF φ ψ φtilde ψtilde x₂) := by
    rw [Set.mem_uIcc]; rcases le_total ψ ψtilde with hle | hge
    · have hp₁ := (terminalFiniteF_le_terminalInfF_le_terminalUpperG Lhat φ ψ φtilde ψtilde
        x₁ hψ0 hle hx₁).1
      have hp₂ := (terminalFiniteF_le_terminalInfF_le_terminalUpperG Lhat φ ψ φtilde ψtilde
        x₂ hψ0 hle hx₂_ne).2
      exact Or.inr ⟨by linarith, by linarith⟩
    · have hn₁ := (terminalUpperG_le_terminalInfF_le_terminalFiniteF Lhat φ ψ φtilde ψtilde
        x₁ hψ0 hge hx₁).2
      have hn₂ := (terminalUpperG_le_terminalInfF_le_terminalFiniteF Lhat φ ψ φtilde ψtilde
        x₂ hψ0 hge hx₂_ne).1
      exact Or.inl ⟨by linarith, by linarith⟩
  rcases intermediate_value_uIcc (continuous_terminalInfF hφ0 hφ1 hψ0).continuousOn h0_mem with
    ⟨xStar, hxStar_mem, hxStar_root⟩
  have habs₁ : |x₁| ≤ |x₂| := by
    rw [hx₁_scale, abs_mul, abs_of_pos ht₁_pos]; nlinarith [abs_nonneg x₂]
  rcases lt_or_gt_of_ne hx₂_ne with hx₂_neg | hx₂_pos
  · have hx₁_neg : x₁ < 0 := by rw [hx₁_scale]; exact mul_neg_of_pos_of_neg ht₁_pos hx₂_neg
    have hmem := hxStar_mem; rw [Set.uIcc_of_ge (by rw [hx₁_scale]; nlinarith : x₂ ≤ x₁)] at hmem
    have hxStar_neg : xStar < 0 := lt_of_le_of_lt hmem.2 hx₁_neg
    exact ⟨by rw [Real.sign_of_neg hx₁_neg, Real.sign_of_neg hx₂_neg], habs₁, xStar, hxStar_mem,
      hxStar_root, by rw [Real.sign_of_neg hxStar_neg, Real.sign_of_neg hx₁_neg],
      by rw [abs_of_neg hx₁_neg, abs_of_neg hxStar_neg]; linarith [hmem.2],
      by rw [abs_of_neg hxStar_neg, abs_of_neg hx₂_neg]; linarith [hmem.1]⟩
  · have hx₁_pos : 0 < x₁ := by rw [hx₁_scale]; exact mul_pos ht₁_pos hx₂_pos
    have hmem := hxStar_mem; rw [Set.uIcc_of_le (by rw [hx₁_scale]; nlinarith : x₁ ≤ x₂)] at hmem
    have hxStar_pos : 0 < xStar := lt_of_lt_of_le hx₁_pos hmem.1
    exact ⟨by rw [Real.sign_of_pos hx₁_pos, Real.sign_of_pos hx₂_pos], habs₁, xStar, hxStar_mem,
      hxStar_root, by rw [Real.sign_of_pos hxStar_pos, Real.sign_of_pos hx₁_pos],
      by rw [abs_of_pos hx₁_pos, abs_of_pos hxStar_pos]; linarith [hmem.1],
      by rw [abs_of_pos hxStar_pos, abs_of_pos hx₂_pos]; linarith [hmem.2]⟩

private lemma terminalQuadratic_eq_of_ne_zero {φ ψ φtilde ψtilde x : ℝ} (hx : x ≠ 0) :
    terminalQuadratic φ ψ φtilde ψtilde x =
      x ^ 2 * (ψtilde + (1 - (terminalGeomRatio φ φtilde x) ^ 2)) - x * (ψtilde - ψ) := by
  rw [terminalQuadratic_apply, terminalGeomRatio_apply]; field_simp [hx]; ring
private lemma terminalInfF_eq_zero_iff_of_psi_ne {φ ψ φtilde ψtilde x : ℝ}
    (hφ0 : 0 ≤ φtilde) (hφ1 : φtilde < 1) (hψ0 : 0 < ψtilde) (hψne : ψ ≠ ψtilde) :
    terminalInfF φ ψ φtilde ψtilde x = 0 ↔
      x ≠ 0 ∧ ((1 ≤ |terminalGeomRatio φ φtilde x| ∧ x = (ψtilde - ψ) / ψtilde) ∨
        (|terminalGeomRatio φ φtilde x| < 1 ∧ terminalQuadratic φ ψ φtilde ψtilde x = 0)) := by
  have hdiff_ne : ψtilde - ψ ≠ 0 := sub_ne_zero.mpr (Ne.symm hψne)
  have h1φ2 : 0 < 1 - φtilde ^ 2 := by nlinarith
  constructor
  · intro hz
    have hx0 : x ≠ 0 := by
      rintro rfl; rw [terminalInfF_def] at hz; simp only [↓reduceIte] at hz
      by_cases hφeq : φ = φtilde <;> simp only [hφeq, ↓reduceIte] at hz
      · exact div_ne_zero hdiff_ne (by linarith) hz
      · exact div_ne_zero hdiff_ne hψ0.ne' hz
    refine ⟨hx0, ?_⟩
    by_cases hr : |terminalGeomRatio φ φtilde x| < 1
    · right; refine ⟨hr, ?_⟩
      rw [terminalInfF_def] at hz; simp only [hx0, hr, ↓reduceIte, sub_eq_zero] at hz
      have hden_ne : ψtilde + (1 - (terminalGeomRatio φ φtilde x) ^ 2) ≠ 0 := by
        linarith [(abs_lt_one_iff_sq_lt_one _).mp hr]
      rw [terminalQuadratic_eq_of_ne_zero hx0]
      linear_combination x * ((div_eq_iff hden_ne).mp hz).symm
    · left; refine ⟨not_lt.mp hr, ?_⟩
      rw [terminalInfF_def] at hz; simp only [hx0, hr, ↓reduceIte, sub_eq_zero] at hz
      exact hz.symm
  · rintro ⟨hx0, ⟨hr_ge, rfl⟩ | ⟨hr_lt, hQx⟩⟩
    · have hnl : ¬ |terminalGeomRatio φ φtilde ((ψtilde - ψ) / ψtilde)| < 1 := not_lt.mpr hr_ge
      rw [terminalInfF_def]; simp only [hx0, hnl, ↓reduceIte, sub_self]
    · have hden_ne : ψtilde + (1 - (terminalGeomRatio φ φtilde x) ^ 2) ≠ 0 := by
        linarith [(abs_lt_one_iff_sq_lt_one _).mp hr_lt]
      rw [terminalQuadratic_eq_of_ne_zero hx0] at hQx
      have hmul : x * (x * (ψtilde + (1 - (terminalGeomRatio φ φtilde x) ^ 2)) -
          (ψtilde - ψ)) = 0 := by linear_combination hQx
      have hdiv : (ψtilde - ψ) / (ψtilde + (1 - (terminalGeomRatio φ φtilde x) ^ 2)) = x := by
        rw [div_eq_iff hden_ne]; linarith [(mul_eq_zero.mp hmul).resolve_left hx0]
      rw [terminalInfF_def]; simp only [hx0, hr_lt, ↓reduceIte, hdiv, sub_self]

/-- Every real root of `f_∞` is **unique** whenever `0 ≤ φ̃ < 1` and `0 < ψ̃`
(proving the numerical observation on `src/proof-tc/proof-tc.tex:90`). -/
theorem existsUnique_terminalInfF_eq_zero (φ ψ φtilde ψtilde : ℝ)
    (hφ0 : 0 ≤ φtilde) (hφ1 : φtilde < 1) (hψ0 : 0 < ψtilde) :
    ∃! xStar : ℝ, terminalInfF φ ψ φtilde ψtilde xStar = 0 := by
  by_cases hψeq : ψ = ψtilde
  · refine ⟨0, by simp [terminalInfF_def, hψeq], fun z hz ↦ ?_⟩
    dsimp only at hz; by_contra hz0
    rw [terminalInfF_eq_max_of_ne_zero hz0, hψeq, sub_self, zero_div, zero_sub, neg_eq_zero] at hz
    exact hz0 hz
  · have hdiff_ne : ψtilde - ψ ≠ 0 := sub_ne_zero.mpr (Ne.symm hψeq)
    let x₁ := (ψtilde - ψ) / (ψtilde + 1)
    have hx₁ : x₁ ≠ 0 := div_ne_zero hdiff_ne (by linarith)
    have hroot₁ : terminalFiniteF 1 φ ψ φtilde ψtilde x₁ = 0 := by
      rw [terminalFiniteF_def, Finset.range_one, Finset.sum_singleton, mul_zero, pow_zero,
        div_one]; simp [x₁]
    rcases (exists_terminalInfF_root_of_terminalFiniteF_eq_zero 1 hφ0 hφ1 hψ0 hx₁ hroot₁).2.2 with
      ⟨x₀, _, hx₀, _⟩
    refine ⟨x₀, hx₀, fun y hy ↦ ?_⟩; dsimp only at hy
    let x₂ := (ψtilde - ψ) / ψtilde
    have hx₂_ne : x₂ ≠ 0 := div_ne_zero hdiff_ne hψ0.ne'
    have hscale : ∀ z : ℝ, terminalInfF φ ψ φtilde ψtilde z = 0 →
        ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ z = t * x₂ := fun z hz ↦ by
      have hz0 := ((terminalInfF_eq_zero_iff_of_psi_ne hφ0 hφ1 hψ0 hψeq).mp hz).1
      let d := max 0 (1 - (terminalGeomRatio φ φtilde z) ^ 2)
      have hd_nn : 0 ≤ d := le_max_left 0 _
      have hz_eq : z = (ψtilde - ψ) / (ψtilde + d) := by
        rw [terminalInfF_eq_max_of_ne_zero hz0, sub_eq_zero] at hz; exact hz.symm
      refine ⟨ψtilde / (ψtilde + d), div_pos hψ0 (by linarith),
        (div_le_one (by linarith)).mpr (by linarith), ?_⟩
      dsimp [x₂]; rw [hz_eq]; field_simp [hψ0.ne', (by linarith : ψtilde + d ≠ 0)]
    let Aq := ψtilde + 1 - φtilde ^ 2
    have hAq_pos : 0 < Aq := by dsimp [Aq]; nlinarith
    by_cases hr₂ : 1 ≤ |terminalGeomRatio φ φtilde x₂|
    · have heq_x₂ : ∀ z : ℝ, terminalInfF φ ψ φtilde ψtilde z = 0 → z = x₂ := fun z hz ↦ by
        rcases (terminalInfF_eq_zero_iff_of_psi_ne hφ0 hφ1 hψ0 hψeq).mp hz with
          ⟨_, ⟨_, hzx₂⟩ | ⟨hrz, hQz⟩⟩
        · exact hzx₂
        · exfalso; rcases hscale z hz with ⟨t, ht_pos, ht_le, hzt⟩
          have ht_lt : t < 1 := lt_of_le_of_ne ht_le
            (by rintro rfl; rw [one_mul] at hzt; subst hzt; linarith)
          have hφne : φ ≠ φtilde := fun h ↦ by
            simp [terminalGeomRatio, h, abs_of_nonneg hφ0] at hr₂; linarith
          have hQ0 : terminalQuadratic φ ψ φtilde ψtilde 0 < 0 := by
            rw [terminalQuadratic_apply]; linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hφne)]
          have hQx₂ : terminalQuadratic φ ψ φtilde ψtilde x₂ ≤ 0 := by
            rw [terminalQuadratic_eq_of_ne_zero hx₂_ne]
            have hψx₂ : ψtilde - ψ = ψtilde * x₂ := by dsimp [x₂]; field_simp [hψ0.ne']
            have hr2_ge : 1 ≤ (terminalGeomRatio φ φtilde x₂) ^ 2 := by
              by_contra hlt; linarith [(abs_lt_one_iff_sq_lt_one _).mpr (not_le.mp hlt)]
            rw [hψx₂, show x₂ ^ 2 * (ψtilde + (1 - (terminalGeomRatio φ φtilde x₂) ^ 2)) -
              x₂ * (ψtilde * x₂) = x₂ ^ 2 * (1 - (terminalGeomRatio φ φtilde x₂) ^ 2) by ring]
            exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x₂) (by linarith)
          have hconv : terminalQuadratic φ ψ φtilde ψtilde (t * x₂) =
              (1 - t) * terminalQuadratic φ ψ φtilde ψtilde 0 +
                t * terminalQuadratic φ ψ φtilde ψtilde x₂ - Aq * t * (1 - t) * x₂ ^ 2 := by
            dsimp [Aq]; simp only [terminalQuadratic_apply]; ring
          rw [hzt] at hQz
          linarith [mul_neg_of_pos_of_neg (by linarith : 0 < 1 - t) hQ0,
            mul_nonpos_of_nonneg_of_nonpos ht_pos.le hQx₂,
            mul_pos (mul_pos (mul_pos hAq_pos ht_pos) (by linarith : 0 < 1 - t))
              (sq_pos_of_ne_zero hx₂_ne)]
      rw [heq_x₂ y hy, heq_x₂ x₀ hx₀]
    · have hQ_of_root : ∀ z : ℝ, terminalInfF φ ψ φtilde ψtilde z = 0 →
          terminalQuadratic φ ψ φtilde ψtilde z = 0 := fun z hz ↦ by
        rcases (terminalInfF_eq_zero_iff_of_psi_ne hφ0 hφ1 hψ0 hψeq).mp hz with
          ⟨_, ⟨hge, rfl⟩ | ⟨_, hQz⟩⟩
        · exact absurd hge hr₂
        · exact hQz
      have hQy := hQ_of_root y hy; have hQx := hQ_of_root x₀ hx₀
      rcases hscale y hy with ⟨ty, hty_pos, _, hy_eq⟩
      rcases hscale x₀ hx₀ with ⟨tx, htx_pos, _, hx_eq⟩
      have hprod_pos : 0 < y * x₀ := by
        rw [show y * x₀ = ty * tx * x₂ ^ 2 by rw [hy_eq, hx_eq]; ring]
        exact mul_pos (mul_pos hty_pos htx_pos) (sq_pos_of_ne_zero hx₂_ne)
      have hvieta : (y - x₀) * (Aq * (y * x₀) + (φ - φtilde) ^ 2) = 0 := by
        dsimp [Aq]; simp only [terminalQuadratic_apply] at hQy hQx
        linear_combination x₀ * hQy - y * hQx
      exact sub_eq_zero.mp ((mul_eq_zero.mp hvieta).resolve_right
        (add_pos_of_pos_of_nonneg (mul_pos hAq_pos hprod_pos) (sq_nonneg _)).ne')

/-- Attainment and maximality of `terminalLargestRootMag` (`0 ≤ φ̃ < 1`, `0 < ψ̃`). -/
theorem exists_root_eq_terminalLargestRootMag {φ ψ φtilde ψtilde : ℝ}
    (hφ0 : 0 ≤ φtilde) (hφ1 : φtilde < 1) (hψ0 : 0 < ψtilde) :
    ∃ xStar : ℝ, terminalInfF φ ψ φtilde ψtilde xStar = 0 ∧
      |xStar| = terminalLargestRootMag φ ψ φtilde ψtilde ∧
      ∀ x : ℝ, terminalInfF φ ψ φtilde ψtilde x = 0 → |x| ≤ |xStar| := by
  rcases existsUnique_terminalInfF_eq_zero φ ψ φtilde ψtilde hφ0 hφ1 hψ0 with
    ⟨xStar, hxStar, huniq⟩
  have hset : {r : ℝ | ∃ x : ℝ, terminalInfF φ ψ φtilde ψtilde x = 0 ∧ r = |x|} = {|xStar|} := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨x, hx, hr⟩ ↦ by rw [hr, huniq x hx], fun hr ↦ ⟨xStar, hxStar, hr⟩⟩
  refine ⟨xStar, hxStar, ?_, fun x hx ↦ by rw [huniq x hx]⟩
  rw [terminalLargestRootMag_def, hset, csSup_singleton]
theorem abs_le_terminalLargestRootMag_of_root {φ ψ φtilde ψtilde x : ℝ}
    (hφ0 : 0 ≤ φtilde) (hφ1 : φtilde < 1) (hψ0 : 0 < ψtilde)
    (hx : terminalInfF φ ψ φtilde ψtilde x = 0) :
    |x| ≤ terminalLargestRootMag φ ψ φtilde ψtilde := by
  rcases exists_root_eq_terminalLargestRootMag hφ0 hφ1 hψ0 with ⟨xStar, _, heq, hmax⟩
  rw [← heq]; exact hmax x hx
theorem terminalLargestRootMag_nonneg {φ ψ φtilde ψtilde : ℝ}
    (hφ0 : 0 ≤ φtilde) (hφ1 : φtilde < 1) (hψ0 : 0 < ψtilde) :
    0 ≤ terminalLargestRootMag φ ψ φtilde ψtilde := by
  rcases exists_root_eq_terminalLargestRootMag hφ0 hφ1 hψ0 with ⟨xStar, _, heq, _⟩
  rw [← heq]; exact abs_nonneg xStar

/-- **Computational characterization of `f_∞`'s roots (`src/proof-tc/proof-tc.tex:90`)**. -/
theorem terminalInfF_root_characterization {φ ψ φtilde ψtilde : ℝ}
    (hφ0 : 0 ≤ φtilde) (hφ1 : φtilde < 1) (hψ0 : 0 < ψtilde) :
    (ψ = ψtilde ∧ terminalInfF φ ψ φtilde ψtilde 0 = 0 ∧
        terminalLargestRootMag φ ψ φtilde ψtilde = 0) ∨
      (ψ ≠ ψtilde ∧
        ¬ Summable (fun l : ℕ ↦ (terminalGeomRatio φ φtilde ((ψtilde - ψ) / ψtilde)) ^ (2 * l)) ∧
        terminalInfF φ ψ φtilde ψtilde ((ψtilde - ψ) / ψtilde) = 0 ∧
        terminalLargestRootMag φ ψ φtilde ψtilde = |ψtilde - ψ| / ψtilde) ∨
      (ψ ≠ ψtilde ∧
        Summable (fun l : ℕ ↦ (terminalGeomRatio φ φtilde ((ψtilde - ψ) / ψtilde)) ^ (2 * l)) ∧
        ∀ x : ℝ, terminalInfF φ ψ φtilde ψtilde x = 0 ↔
          x ≠ 0 ∧ Summable (fun l : ℕ ↦ (terminalGeomRatio φ φtilde x) ^ (2 * l)) ∧
            terminalQuadratic φ ψ φtilde ψtilde x = 0) := by
  by_cases hψeq : ψ = ψtilde
  · left
    have h0 : terminalInfF φ ψ φtilde ψtilde 0 = 0 := by simp [terminalInfF_def, hψeq]
    rcases exists_root_eq_terminalLargestRootMag hφ0 hφ1 hψ0 with ⟨xStar, hxStar, heq, _⟩
    rcases existsUnique_terminalInfF_eq_zero φ ψ φtilde ψtilde hφ0 hφ1 hψ0 with ⟨_, _, huniq⟩
    exact ⟨hψeq, h0, by rw [← heq, huniq xStar hxStar, ← huniq 0 h0, abs_zero]⟩
  · right
    let x₂ := (ψtilde - ψ) / ψtilde
    have hx₂_ne : x₂ ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm hψeq)) hψ0.ne'
    by_cases hsum₂ : Summable (fun l : ℕ ↦ (terminalGeomRatio φ φtilde x₂) ^ (2 * l))
    · right; refine ⟨hψeq, hsum₂, fun x ↦ ?_⟩
      have hr₂ := (summable_terminalGeomRatio_even_pow_iff φ φtilde x₂).mp hsum₂
      rw [terminalInfF_eq_zero_iff_of_psi_ne hφ0 hφ1 hψ0 hψeq,
        summable_terminalGeomRatio_even_pow_iff]
      refine ⟨fun ⟨hx0, hcases⟩ ↦ ⟨hx0, ?_⟩, fun ⟨hx0, hrx, hQx⟩ ↦ ⟨hx0, Or.inr ⟨hrx, hQx⟩⟩⟩
      rcases hcases with ⟨hge, rfl⟩ | hconv
      · exact absurd hr₂ (not_lt.mpr hge)
      · exact hconv
    · left
      have hr₂_ge : 1 ≤ |terminalGeomRatio φ φtilde x₂| := not_lt.mp fun h ↦
        hsum₂ ((summable_terminalGeomRatio_even_pow_iff φ φtilde x₂).mpr h)
      have hx₂_root : terminalInfF φ ψ φtilde ψtilde x₂ = 0 :=
        (terminalInfF_eq_zero_iff_of_psi_ne hφ0 hφ1 hψ0 hψeq).mpr ⟨hx₂_ne, Or.inl ⟨hr₂_ge, rfl⟩⟩
      rcases exists_root_eq_terminalLargestRootMag hφ0 hφ1 hψ0 with ⟨xStar, hxStar, heq, _⟩
      rcases existsUnique_terminalInfF_eq_zero φ ψ φtilde ψtilde hφ0 hφ1 hψ0 with ⟨_, _, huniq⟩
      refine ⟨hψeq, hsum₂, hx₂_root, ?_⟩
      rw [← heq, huniq xStar hxStar, ← huniq x₂ hx₂_root]
      dsimp [x₂]; rw [abs_div, abs_of_pos hψ0]

/-- Every real eigenvalue `x` of `terminalModalIterMatrix` satisfies
`|x| ≤ terminalLargestRootMag`. -/
theorem abs_real_eigenvalue_terminalModalIterMatrix_le_terminalLargestRootMag (Lhat : ℕ)
    [NeZero Lhat] {φ ψ φtilde ψtilde x : ℝ}
    (hφ0 : 0 ≤ φtilde) (hφ1 : φtilde < 1) (hψ0 : 0 < ψtilde)
    (hx_spec : (x : ℂ) ∈ spectrum ℂ
      ((terminalModalIterMatrix Lhat φtilde ψtilde φ ψ).map Complex.ofReal)) :
    |x| ≤ terminalLargestRootMag φ ψ φtilde ψtilde := by
  rcases real_eigenvalue_terminalModalIterMatrix_eq_zero_or_finiteF_eq_zero Lhat hψ0 hx_spec with
    rfl | hfin
  · rw [abs_zero]; exact terminalLargestRootMag_nonneg hφ0 hφ1 hψ0
  · by_cases hx0 : x = 0
    · subst hx0; rw [abs_zero]; exact terminalLargestRootMag_nonneg hφ0 hφ1 hψ0
    · rcases (exists_terminalInfF_root_of_terminalFiniteF_eq_zero Lhat hφ0 hφ1 hψ0 hx0 hfin).2.2
        with ⟨xStar, _, hxStar_root, _, hle, _⟩
      exact hle.trans (abs_le_terminalLargestRootMag_of_root hφ0 hφ1 hψ0 hxStar_root)

/-! ### Section 6.3: Theorem 3.8 (repaired with `|x*|`) and Erratum 5 counterexample -/

/-- Single-mode terminal-cost ParaOpt convergence bound `max(|φ - φ̃| / (1 - φ̃), |x*|)`
(Theorem 3.8, repaired with `|x*|`). -/
noncomputable def terminalModalBound (φ ψ φtilde ψtilde : ℝ) : ℝ :=
  max (|φ - φtilde| / (1 - φtilde)) (terminalLargestRootMag φ ψ φtilde ψtilde)
theorem terminalModalBound_def (φ ψ φtilde ψtilde : ℝ) :
    terminalModalBound φ ψ φtilde ψtilde =
      max (|φ - φtilde| / (1 - φtilde)) (terminalLargestRootMag φ ψ φtilde ψtilde) := by rfl
@[simp] theorem terminalModalBound_apply (φ ψ φtilde ψtilde : ℝ) :
    terminalModalBound φ ψ φtilde ψtilde =
      max (|φ - φtilde| / (1 - φtilde)) (terminalLargestRootMag φ ψ φtilde ψtilde) := by rfl

/-- Global terminal-cost ParaOpt convergence bound
`ρ* := max_{m : Fin M} max(|φ_m - φ̃_m| / (1 - φ̃_m), |x*_m|)` (Theorem 3.8, repaired). -/
noncomputable def terminalRhoStar {M : ℕ} [NeZero M] (φ ψ φtilde ψtilde : Fin M → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun m : Fin M ↦ terminalModalBound (φ m) (ψ m) (φtilde m) (ψtilde m))
theorem terminalRhoStar_def {M : ℕ} [NeZero M] (φ ψ φtilde ψtilde : Fin M → ℝ) :
    terminalRhoStar φ ψ φtilde ψtilde =
      Finset.univ.sup' Finset.univ_nonempty
        (fun m : Fin M ↦ terminalModalBound (φ m) (ψ m) (φtilde m) (ψtilde m)) := by rfl

/-- Modal Theorem 3.8 bound on `terminalModalIterMatrix`. -/
theorem realSpectralRadius_terminalModalIterMatrix_le_terminalModalBound (Lhat : ℕ) [NeZero Lhat]
    {φ ψ φtilde ψtilde : ℝ} (hφ0 : 0 ≤ φtilde) (hφ1 : φtilde < 1) (hψ0 : 0 < ψtilde) :
    realSpectralRadius (terminalModalIterMatrix Lhat φtilde ψtilde φ ψ) ≤
      terminalModalBound φ ψ φtilde ψtilde := by
  rw [terminalModalBound_def, realSpectralRadius_le_iff
    (le_trans (div_nonneg (abs_nonneg _) (by linarith)) (le_max_left _ _))]
  intro μ hμ; by_cases him : μ.im = 0
  · rw [show μ = (μ.re : ℂ) from Complex.ext rfl him] at hμ ⊢
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (abs_real_eigenvalue_terminalModalIterMatrix_le_terminalLargestRootMag Lhat
      hφ0 hφ1 hψ0 hμ).trans (le_max_right _ _)
  · exact (norm_nonreal_eigenvalue_terminalModalIterMatrix_le Lhat hφ0 hφ1 hψ0.le hμ him).trans
      (le_max_left _ _)

/-- **Theorem 3.8 (repaired, real spectral radius)** (`\label{thm:conv:conv:tc-gen}`,
`src/conv/conv.tex:24-30`). -/
theorem realSpectralRadius_terminalIterMatrix_le_terminalRhoStar (Lhat : ℕ) [NeZero Lhat]
    {M : ℕ} [NeZero M] {V K Φ Ψ Φtilde Ψtilde : Matrix (Fin M) (Fin M) ℝ}
    {σ φ ψ φtilde ψtilde : Fin M → ℝ}
    (hsim : IsSimultaneousEigenbasis V K Φ Ψ Φtilde Ψtilde σ φ ψ φtilde ψtilde)
    (hadm : ∀ m : Fin M, IsAdmissibleModalPair (φ m) (ψ m) (φtilde m) (ψtilde m)) :
    realSpectralRadius (paraOptIterMatrix
      (terminalSystemMatrix Lhat Φtilde Φtilde Ψtilde 0)
      (terminalSystemMatrix Lhat Φ Φ Ψ 0)) ≤
      terminalRhoStar φ ψ φtilde ψtilde := by
  have hψtilde : ∀ m : Fin M, 0 ≤ ψtilde m :=
    fun m ↦ ((isAdmissibleModalPair_iff _ _ _ _).mp (hadm m)).2.2.2.le
  rw [realSpectralRadius_terminalIterMatrix_eq_sup' Lhat hsim hψtilde, terminalRhoStar_def]
  refine Finset.sup'_le Finset.univ_nonempty _ fun m _ ↦ ?_
  rcases (isAdmissibleModalPair_iff _ _ _ _).mp (hadm m) with ⟨_, hφ0, hφ1, hψ0⟩
  exact (realSpectralRadius_terminalModalIterMatrix_le_terminalModalBound Lhat
    hφ0.le hφ1 hψ0).trans
    (Finset.le_sup' (fun k : Fin M ↦ terminalModalBound (φ k) (ψ k) (φtilde k) (ψtilde k))
      (Finset.mem_univ m))

/-- **Theorem 3.8 (repaired, `spectralRadius ℂ` form)**. -/
theorem spectralRadius_terminalIterMatrix_le_terminalRhoStar (Lhat : ℕ) [NeZero Lhat]
    {M : ℕ} [NeZero M] {V K Φ Ψ Φtilde Ψtilde : Matrix (Fin M) (Fin M) ℝ}
    {σ φ ψ φtilde ψtilde : Fin M → ℝ}
    (hsim : IsSimultaneousEigenbasis V K Φ Ψ Φtilde Ψtilde σ φ ψ φtilde ψtilde)
    (hadm : ∀ m : Fin M, IsAdmissibleModalPair (φ m) (ψ m) (φtilde m) (ψtilde m)) :
    spectralRadius ℂ ((paraOptIterMatrix
      (terminalSystemMatrix Lhat Φtilde Φtilde Ψtilde 0)
      (terminalSystemMatrix Lhat Φ Φ Ψ 0)).map Complex.ofReal) ≤
      ENNReal.ofReal (terminalRhoStar φ ψ φtilde ψtilde) := by
  rw [← ennreal_ofReal_realSpectralRadius]
  exact ENNReal.ofReal_le_ofReal
    (realSpectralRadius_terminalIterMatrix_le_terminalRhoStar Lhat hsim hadm)

/-- **Theorem 3.8 with explicit Assumption 3.2 symmetry blocks**. -/
theorem realSpectralRadius_affineTerminalIterMatrix_le_terminalRhoStar (Lhat : ℕ) [NeZero Lhat]
    {M : ℕ} [NeZero M]
    {V K ΦP ΦQ ΨP ΨQ Φ Ψ ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ Φtilde Ψtilde : Matrix (Fin M) (Fin M) ℝ}
    {σ φ ψ φtilde ψtilde : Fin M → ℝ}
    (hsym : IsTerminalPropagatorSymmetry ΦP ΦQ ΨP ΨQ Φ Ψ)
    (hsymTilde : IsTerminalPropagatorSymmetry ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ Φtilde Ψtilde)
    (hsim : IsSimultaneousEigenbasis V K Φ Ψ Φtilde Ψtilde σ φ ψ φtilde ψtilde)
    (hadm : ∀ m : Fin M, IsAdmissibleModalPair (φ m) (ψ m) (φtilde m) (ψtilde m)) :
    realSpectralRadius (paraOptIterMatrix
      (affineSystemMatrix Lhat ΦtildeP ΦtildeQ ΨtildeP ΨtildeQ 1)
      (affineSystemMatrix Lhat ΦP ΦQ ΨP ΨQ 1)) ≤
      terminalRhoStar φ ψ φtilde ψtilde := by
  rcases (isTerminalPropagatorSymmetry_iff _ _ _ _ _ _).mp hsym with ⟨rfl, rfl, rfl, rfl⟩
  rcases (isTerminalPropagatorSymmetry_iff _ _ _ _ _ _).mp hsymTilde with ⟨rfl, rfl, rfl, rfl⟩
  rw [← terminalSystemMatrix_def, ← terminalSystemMatrix_def]
  exact realSpectralRadius_terminalIterMatrix_le_terminalRhoStar Lhat hsim hadm

/-- **Erratum 5 counterexample (signed `x*` vs. `|x*|` in Theorem 3.8, Eq. (3.16))**:
for `M = 1`, `L̂ = 1`, `K = !![1]`, `ΔT = 1`, `γ = 1/10`, exact fine propagator
(`φ = exp(-1)`, `ψ = 5 (1 - exp(-2))`, Lemma 3.5) and 1-step FDTO implicit-Euler coarse
propagator (`φ̃ = 1/2`, `ψ̃ = 5/2`, Lemma 3.3), Assumptions 3.2 and 3.3 hold, `f_∞` has a unique
real root `x* < 0`, and `max(|φ - φ̃| / (1 - φ̃), x*) < realSpectralRadius S`. -/
theorem erratum5_thm3_8_signed_xstar_counterexample :
    let φ : ℝ := Real.exp (-1)
    let ψ : ℝ := 5 * (1 - Real.exp (-2))
    let φtilde : ℝ := 1 / 2
    let ψtilde : ℝ := 5 / 2
    let K : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let d1 (c : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ c
    let S := paraOptIterMatrix (terminalSystemMatrix 1 (d1 φtilde) (d1 φtilde) (d1 ψtilde) 0)
      (terminalSystemMatrix 1 (d1 φ) (d1 φ) (d1 ψ) 0)
    IsSimultaneousEigenbasis 1 K (d1 φ) (d1 ψ) (d1 φtilde) (d1 ψtilde)
      (fun _ ↦ 1) (fun _ ↦ φ) (fun _ ↦ ψ) (fun _ ↦ φtilde) (fun _ ↦ ψtilde) ∧
    IsAdmissibleModalPair φ ψ φtilde ψtilde ∧
    ∃ xStar : ℝ, terminalInfF φ ψ φtilde ψtilde xStar = 0 ∧
      (∀ x : ℝ, terminalInfF φ ψ φtilde ψtilde x = 0 → x = xStar) ∧ xStar < 0 ∧
      max (|φ - φtilde| / (1 - φtilde)) xStar < realSpectralRadius S := by
  intro φ ψ φtilde ψtilde K d1 S
  have hexp1_gt : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hφ_pos : 0 < φ := Real.exp_pos (-1)
  have hφ_lt_half : φ < 1 / 2 := by
    dsimp [φ]; rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
  have hφ_gt : (1024 / 3125 : ℝ) < φ := by
    have h5 : (4 / 5 : ℝ) < Real.exp (-1 / 5) := by
      linarith [Real.add_one_lt_exp (show (-1 / 5 : ℝ) ≠ 0 by norm_num)]
    have hpow := pow_lt_pow_left₀ h5 (by norm_num) (show 5 ≠ 0 by norm_num)
    rw [← Real.exp_nat_mul, show (5 : ℕ) * (-1 / 5 : ℝ) = -1 by norm_num] at hpow
    linarith [show ((4 / 5 : ℝ) ^ 5) = 1024 / 3125 by norm_num]
  have hexp2_lt : Real.exp (-2) < 1 / 4 := by
    rw [show Real.exp (-2) = φ ^ 2 by dsimp [φ]; rw [← Real.exp_nat_mul]; congr 1; norm_num]
    nlinarith
  have hψ_gt : (15 / 4 : ℝ) < ψ := by dsimp [ψ]; linarith
  have hsim : IsSimultaneousEigenbasis 1 K (d1 φ) (d1 ψ) (d1 φtilde) (d1 ψtilde)
      (fun _ ↦ 1) (fun _ ↦ φ) (fun _ ↦ ψ) (fun _ ↦ φtilde) (fun _ ↦ ψtilde) := by
    rw [isSimultaneousEigenbasis_iff]
    refine ⟨isUnit_one, ?_, by simp [d1], by simp [d1], by simp [d1], by simp [d1]⟩
    ext i j; fin_cases i; fin_cases j; simp [K]
  have hadm : IsAdmissibleModalPair φ ψ φtilde ψtilde := by
    rw [isAdmissibleModalPair_iff]
    exact ⟨⟨hφ_pos, by linarith, by linarith⟩, by dsimp [φtilde, ψtilde]; norm_num⟩
  refine ⟨hsim, hadm, ?_⟩
  rcases existsUnique_terminalInfF_eq_zero φ ψ φtilde ψtilde
      (by dsimp [φtilde]; norm_num) (by dsimp [φtilde]; norm_num)
      (by dsimp [ψtilde]; norm_num) with ⟨xStar, hxStar_root, hxStar_uniq⟩
  have hxStar_neg : xStar < 0 := by
    have hx0 : xStar ≠ 0 := ((terminalInfF_eq_zero_iff_of_psi_ne (by dsimp [φtilde]; norm_num)
      (by dsimp [φtilde]; norm_num) (by dsimp [ψtilde]; norm_num)
      (by dsimp [ψtilde]; linarith)).mp hxStar_root).1
    have h := hxStar_root; rw [terminalInfF_eq_max_of_ne_zero hx0, sub_eq_zero] at h; rw [← h]
    have hd : 0 ≤ max 0 (1 - (terminalGeomRatio φ φtilde xStar) ^ 2) := le_max_left 0 _
    exact div_neg_of_neg_of_pos (by dsimp [ψtilde]; linarith) (by dsimp [ψtilde]; linarith)
  have hS_radius : (ψ - ψtilde) / (1 + ψtilde) ≤ realSpectralRadius S := by
    let μ : ℝ := (ψtilde - ψ) / (1 + ψtilde)
    let z : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 1)
    have hz : z ≠ 0 := fun h0 ↦ by have := congrFun h0 (Sum.inl 0); simp [z] at this
    set Atilde := terminalModalMatrix 1 φtilde ψtilde
    set A := terminalModalMatrix 1 φ ψ
    have hdet : IsUnit Atilde.det := (Matrix.isUnit_iff_isUnit_det Atilde).mp
      (isUnit_terminalModalMatrix 1 φtilde (by dsimp [ψtilde]; norm_num))
    have hlast1 : lastTimeIdx 1 = (0 : Fin 1) := Fin.ext (by simp)
    have hpos : (1 + ψtilde : ℝ) ≠ 0 := by dsimp [ψtilde]; norm_num
    have hAz : A *ᵥ z = ((1 + ψ) / (1 + ψtilde)) • (Atilde *ᵥ z) := by
      dsimp [A, Atilde, z]
      rw [terminalModalMatrix_def, terminalModalMatrix_def, Matrix.fromBlocks_mulVec,
        Matrix.fromBlocks_mulVec]
      ext (i | i) <;> fin_cases i
      · simp [Matrix.mulVec, dotProduct, bidiagSub_apply]; field_simp [hpos]
      · simp [Matrix.mulVec, dotProduct, bidiagSub_apply, lastDiagUnit_apply, hlast1]
    have hSz : terminalModalIterMatrix 1 φtilde ψtilde φ ψ *ᵥ z = μ • z := by
      rw [terminalModalIterMatrix_def]; change (1 - Atilde⁻¹ * A) *ᵥ z = μ • z
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hAz, Matrix.mulVec_smul,
        Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      ext s; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, μ]; field_simp [hpos]; ring
    have hzC_eq : ((terminalModalIterMatrix 1 φtilde ψtilde φ ψ).map Complex.ofReal) *ᵥ
        (fun s ↦ (z s : ℂ)) = (μ : ℂ) • (fun s ↦ (z s : ℂ)) := by
      ext s; simpa [Matrix.mulVec, dotProduct] using
        congrArg (Complex.ofReal : ℝ → ℂ) (congrFun hSz s)
    have hμ_S : (μ : ℂ) ∈ spectrum ℂ (S.map Complex.ofReal) := by
      rw [spectrum_terminalIterMatrix_eq_iUnion 1 hsim (fun _ ↦ by dsimp [ψtilde]; norm_num),
        Set.mem_iUnion]
      exact ⟨0, mem_spectrum_of_mulVec_eq_smul
        (fun h0 ↦ hz (funext fun s ↦ Complex.ofReal_injective (congrFun h0 s))) hzC_eq⟩
    have hnorm := norm_le_realSpectralRadius_of_mem_spectrum hμ_S
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (div_neg_of_neg_of_pos
      (by dsimp [ψtilde]; linarith) (by dsimp [ψtilde]; norm_num))] at hnorm
    linarith [show -μ = (ψ - ψtilde) / (1 + ψtilde) by dsimp [μ]; ring]
  have hmax_eq : max (|φ - φtilde| / (1 - φtilde)) xStar = 1 - 2 * φ := by
    rw [show |φ - φtilde| / (1 - φtilde) = 1 - 2 * φ by
      rw [abs_of_neg (show φ - φtilde < 0 by dsimp [φtilde]; linarith)]; dsimp [φtilde]; ring]
    exact max_eq_left (by linarith)
  refine ⟨xStar, hxStar_root, hxStar_uniq, hxStar_neg, ?_⟩
  have hlb : (5 / 14 : ℝ) < (ψ - ψtilde) / (1 + ψtilde) := by
    dsimp [ψtilde]; rw [lt_div_iff₀ (by norm_num)]; linarith
  linarith

end Papers.arxiv_2304_09235
