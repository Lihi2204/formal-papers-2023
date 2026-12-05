module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Granet, "Wavelet representation of
   hardcore bosons", arXiv:2303.17494 (v1), https://arxiv.org/abs/2303.17494, DOI:
   https://doi.org/10.1088/1742-5468/ad082c. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17494.FormFactors

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Exact Many-Body Dynamics in the Wavelet Basis (§3.1 & §3.2)

Formalizes Section 3.1 (`\label{timeout}`, Eq. 396) and the completion of Section 3.2 of Etienne
Granet, *"Wavelet representation of hardcore bosons"*, `arXiv:2303.17494v1`, under standard Lean
axioms:

1. **Lemma 2 (`\label{andreief}`, L513–518)**: instantiations `andreief_finset`,
   `andreief_wavelet`, and `andreief_ring` of the finite and `ℓ²` Andréief identities from
   `PaperLib.LinearAlgebra.Determinant.Andreief`.
2. **Trotter `N`-particle form factors (`\label{rec}`, Eqs. 494, 502, 521, 525)**:
   `trotterFormFactor`, `trotterFormFactor_eq_det`, the `m + 1` Andréief recurrence
   `trotterFormFactor_succ_andreief`, and Trotter convergence `tendsto_trotterFormFactor_eq_det`.
3. **Theorem 1 (`\label{eith}`, Eqs. 470–490) & `v = 0` consistency**:
   `evolutionSlaterOp`, `theorem_formFactor_evolution`, `fockSignedWaveletState`, and the free
   (`v = 0`) Hamiltonian consistency identity (`tildePsiOp = refl`, `dressedPsi = freeGreen`,
   and eigenstate phase evolution `e^{-i t E(λ̄)}`).
4. **Wavelet expectation expansion (`\label{timeout}`, Eq. 396)**:
   `expectation_wavelet_expansion` and its constant-potential specialization
   `expectation_wavelet_expansion_of_const`.
5. **Non-differentiability remark (L575) & non-vacuous `N = 2` witness**:
   `not_differentiableAt_freeGreen_zero` at `L = 1, n = 1, u = ⟨0, 0⟩` and
   `twoParticle_freeEvolution_ne_zero` at `N = 2, n = 2, L = 1`.
6. **Physical Fock-space Girardeau bridge**: `BosonWaveletSector`, `bosonWaveletBasis`,
   unitary equivalence `slaterToBosonWaveletEquiv`, and `bosonWaveletEvolution` on
   `BosonFockSpace L` matching `theorem_bosonWaveletEvolution_eq_det` and
   `bosonWaveletEvolution_free_inner_fockEigenstate`.

## Source correspondence

In `main.tex` (`arXiv:2303.17494v1`):
* §3.1 (`\label{timeout}`, Eq. 396): `expectation_wavelet_expansion`,
  `expectation_wavelet_expansion_of_const`.
* §3.2, Lemma 2 (`\label{andreief}`, L513–518): `andreief_finset`, `andreief_wavelet`,
  `andreief_ring`.
* §3.2, Trotter form factors (`\label{rec}`, Eqs. 494, 498–531): `trotterFormFactor_eq_det`,
  `freeGreen_det_eq_andreief_ring`, `trotterFormFactor_succ_andreief`,
  `tendsto_trotterFormFactor_eq_det`.
* §3.2, Theorem 1 (`\label{eith}`, Eqs. 470–490): `evolutionSlaterOp`,
  `theorem_formFactor_evolution`, `tildePsiOp_zero_potential`, `dressedPsiOp_zero_potential`,
  `tsum_fockEigenstate_freeEvolution`, `slaterToBosonWaveletEquiv`, `bosonWaveletEvolution`,
  `theorem_bosonWaveletEvolution_eq_det`, `bosonWaveletEvolution_free_inner_fockEigenstate`.
* §3.2 remark (L575): `not_differentiableAt_freeGreen_zero`.

## Formalization Notes

* `main.tex` L516 writes `k ∈ K` on the right-hand side of the Andréief identity instead of
  `k ∈ S`.
* `main.tex` L509 writes `\langle \bar{\alpha} |` instead of `\langle \bar{\gamma} |` in the
  intermediate resolution of identity, and L521 & Eq. (529) reverse the arguments of
  `\varphi(\lambda, \bar{\alpha})` relative to Eq. (410).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology ENNReal InnerProductSpace

namespace Papers.arxiv_2303_17494

/-! ### 1. Lemma 2 Instantiation (Andréief Identities, L513–518) -/

/-- **Lemma 2 (`\label{andreief}`, L513–518, finite case)**: Andréief identity over a finite
ordered set `s : Finset ι` (note `main.tex` L516 writes `k ∈ K` instead of `k ∈ S`). -/
theorem andreief_finset {N : ℕ} {R ι : Type*} [CommRing R] [LinearOrder ι]
    (s : Finset ι) (f : Fin N → ι → R) (g : ι → Fin N → R) :
    ∑ k : Fin N ↪o s,
      (Matrix.of fun i j : Fin N ↦ f i (k j : ι)).det *
        (Matrix.of fun i j : Fin N ↦ g (k i : ι) j).det =
      (Matrix.of fun i j : Fin N ↦ ∑ x ∈ s, f i x * g x j).det :=
  Matrix.sum_emb_det_mul_det_eq_det_sum s f g

/-- **Lemma 2 (`\label{andreief}`, wavelet-mode `ℓ²` case)**: infinite-sum Andréief identity over
strictly increasing `N`-tuples in `WaveletMode n`. -/
theorem andreief_wavelet {n N : ℕ} (f : Fin N → WaveletMode n → ℂ)
    (g : WaveletMode n → Fin N → ℂ)
    (hf : ∀ i : Fin N, Summable fun w : WaveletMode n ↦ ‖f i w‖ ^ 2)
    (hg : ∀ j : Fin N, Summable fun w : WaveletMode n ↦ ‖g w j‖ ^ 2) :
    ∑' γ : {γ : Fin N → WaveletMode n // StrictMono γ},
      (Matrix.of fun i j : Fin N ↦ f i (γ.1 j)).det *
        (Matrix.of fun i j : Fin N ↦ g (γ.1 i) j).det =
      (Matrix.of fun i j : Fin N ↦ ∑' w : WaveletMode n, f i w * g w j).det :=
  Matrix.tsum_det_mul_det_eq_det_tsum_of_sq f g hf hg

/-- **Lemma 2 (`\label{andreief}`, ring-momentum `ℓ²` case)**: infinite-sum Andréief identity over
strictly increasing `N`-tuples in `ℤ` indexing the ring momenta `K`. -/
theorem andreief_ring {N : ℕ} (f : Fin N → ℤ → ℂ) (g : ℤ → Fin N → ℂ)
    (hf : ∀ i : Fin N, Summable fun m : ℤ ↦ ‖f i m‖ ^ 2)
    (hg : ∀ j : Fin N, Summable fun m : ℤ ↦ ‖g m j‖ ^ 2) :
    ∑' m : {m : Fin N → ℤ // StrictMono m},
      (Matrix.of fun i j : Fin N ↦ f i (m.1 j)).det *
        (Matrix.of fun i j : Fin N ↦ g (m.1 i) j).det =
      (Matrix.of fun i j : Fin N ↦ ∑' k : ℤ, f i k * g k j).det :=
  Matrix.tsum_det_mul_det_eq_det_tsum_of_sq f g hf hg

/-! ### 2. Trotter `N`-Particle Form Factors (`\label{rec}`, Eqs. 494, 502, 521, 525) -/

private lemma norm_cexp_neg_I_mul_real (r : ℝ) :
    ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  rw [show -Complex.I * (r : ℂ) = ((-r : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma lp_norm_sq_summable' {ι : Type*} (ψ : lp (fun _ : ι ↦ ℂ) 2) :
    Summable fun i : ι ↦ ‖ψ i‖ ^ 2 := by
  have h := lp.memℓp ψ
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at h
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using h

private lemma det_mul_col_scale {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (d : Fin N → ℂ) :
    (Matrix.of fun i j : Fin N ↦ A i j * d j).det = A.det * ∏ j : Fin N, d j := by
  have hmul : (Matrix.of fun i j : Fin N ↦ A i j * d j) = A * Matrix.diagonal d := by
    ext i j; simp [Matrix.mul_diagonal]
  rw [hmul, Matrix.det_mul, Matrix.det_diagonal]

private lemma det_mul_row_scale {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (d : Fin N → ℂ) :
    (Matrix.of fun i j : Fin N ↦ d i * A i j).det = (∏ i : Fin N, d i) * A.det := by
  have hmul : (Matrix.of fun i j : Fin N ↦ d i * A i j) = Matrix.diagonal d * A := by
    ext i j; simp [Matrix.diagonal_mul]
  rw [hmul, Matrix.det_mul, Matrix.det_diagonal]

private lemma slaterMapEquiv_refl (n N : ℕ) :
    slaterMapEquiv (N := N) (LinearIsometryEquiv.refl ℂ (WaveletSpace n)) =
      LinearIsometryEquiv.refl ℂ (SlaterSector n N) := by
  classical
  have hclm :
      (slaterMapEquiv (N := N) (LinearIsometryEquiv.refl ℂ (WaveletSpace n))
        ).toContinuousLinearEquiv.toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (SlaterSector n N) := by
    refine ContinuousLinearMap.ext_on
      ((Submodule.dense_iff_topologicalClosure_eq_top
        (s := Submodule.span ℂ (Set.range (slaterBasis n N)))).mpr
        (slaterBasis n N).dense_span) fun _ ⟨β, hβ⟩ ↦ ?_
    subst hβ
    apply (slaterBasis n N).repr.injective
    ext α
    simp only [HilbertBasis.repr_apply_apply, ContinuousLinearMap.id_apply]
    change ⟪slaterBasis n N α, slaterMapEquiv (LinearIsometryEquiv.refl ℂ (WaveletSpace n))
      (slaterBasis n N β)⟫_ℂ = ⟪slaterBasis n N α, slaterBasis n N β⟫_ℂ
    rw [slaterMapEquiv_basis_det, orthonormal_iff_ite.mp (slaterBasis n N).orthonormal]
    by_cases hab : α = β
    · subst hab
      rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      have h1 : (Matrix.of fun i j : Fin N ↦
          ⟪waveletBasisVec (α.1 i), waveletBasisVec (α.1 j)⟫_ℂ) = 1 := by
        ext i j
        simp [Matrix.one_apply, α.2.injective.eq_iff, eq_comm]
      simpa using congrArg Matrix.det h1
    · rw [ite_eq_right_iff.mpr fun h ↦ (hab h).elim]
      by_contra hdet
      have hex : ∃ i₀ : Fin N, ∀ j : Fin N, α.1 i₀ ≠ β.1 j := by
        by_contra hall; push Not at hall
        have himg : Finset.univ.image α.1 = Finset.univ.image β.1 :=
          Finset.eq_of_subset_of_card_le
            (Finset.image_subset_iff.mpr fun i _ ↦ let ⟨j, hj⟩ := hall i; Finset.mem_image.mpr
              ⟨j, Finset.mem_univ _, hj.symm⟩)
            (by rw [Finset.card_image_of_injective _ α.2.injective,
              Finset.card_image_of_injective _ β.2.injective])
        have hs : (Finset.univ.image α.1).card = N := by
          rw [Finset.card_image_of_injective _ α.2.injective, Finset.card_fin]
        exact hab (Subtype.ext (funext fun i ↦ (congrFun (Finset.orderEmbOfFin_unique hs
          (fun i ↦ Finset.mem_image_of_mem α.1 (Finset.mem_univ i)) α.2) i).trans
          (congrFun (Finset.orderEmbOfFin_unique hs
            (fun i ↦ himg ▸ Finset.mem_image_of_mem β.1 (Finset.mem_univ i)) β.2) i).symm))
      obtain ⟨i₀, hi₀⟩ := hex
      exact hdet (Matrix.det_eq_zero_of_row_eq_zero i₀ fun j ↦ by simp [(hi₀ j).symm])
  exact LinearIsometryEquiv.ext fun ψ ↦ DFunLike.congr_fun hclm ψ

private lemma slaterMapEquiv_symm {n N : ℕ} (U : WaveletSpace n ≃ₗᵢ[ℂ] WaveletSpace n) :
    (slaterMapEquiv (N := N) U).symm = slaterMapEquiv (N := N) U.symm := by
  refine LinearIsometryEquiv.ext fun ψ ↦ ?_
  apply (slaterMapEquiv (N := N) U).injective
  rw [LinearIsometryEquiv.apply_symm_apply, ← LinearIsometryEquiv.trans_apply,
    ← slaterMapEquiv_trans, LinearIsometryEquiv.symm_trans_self, slaterMapEquiv_refl]
  rfl

/-- `m`-step Trotter `N`-particle form factor `F_m(ᾱ, β̄)` (`Eq. 498`, `Eq. 502`). -/
def trotterFormFactor (L : ℝ) {n N : ℕ} (hL : 0 < L) (hn : 0 < n) (v : ℝ → Fin n → ℝ)
    (dt : ℝ) (m : ℕ) (α β : {α : Fin N → WaveletMode n // StrictMono α}) : ℂ :=
  ⟪slaterBasis n N α, slaterMapEquiv (trotterEquiv L hL hn v dt m) (slaterBasis n N β)⟫_ℂ

theorem trotterFormFactor_def (L : ℝ) {n N : ℕ} (hL : 0 < L) (hn : 0 < n) (v : ℝ → Fin n → ℝ)
    (dt : ℝ) (m : ℕ) (α β : {α : Fin N → WaveletMode n // StrictMono α}) :
    trotterFormFactor L hL hn v dt m α β =
      ⟪slaterBasis n N α,
        slaterMapEquiv (trotterEquiv L hL hn v dt m) (slaterBasis n N β)⟫_ℂ := by
  rfl

@[simp]
theorem trotterFormFactor_apply (L : ℝ) {n N : ℕ} (hL : 0 < L) (hn : 0 < n) (v : ℝ → Fin n → ℝ)
    (dt : ℝ) (m : ℕ) (α β : {α : Fin N → WaveletMode n // StrictMono α}) :
    trotterFormFactor L hL hn v dt m α β =
      ⟪slaterBasis n N α,
        slaterMapEquiv (trotterEquiv L hL hn v dt m) (slaterBasis n N β)⟫_ℂ := by
  rfl

/-- **Trotter `N`-particle determinant formula (`\label{rec}`, Eq. 502)**:
`F_m(ᾱ, β̄) = det_{i,j} ψ_t^{(m)}(ᾱ_i, β̄_j)`. -/
theorem trotterFormFactor_eq_det (L : ℝ) {n N : ℕ} (hL : 0 < L) (hn : 0 < n) (v : ℝ → Fin n → ℝ)
    (dt : ℝ) (m : ℕ) (α β : {α : Fin N → WaveletMode n // StrictMono α}) :
    trotterFormFactor L hL hn v dt m α β =
      (Matrix.of fun i j : Fin N ↦ trotterKernel L hL hn v dt m (α.1 i) (β.1 j)).det := by
  rw [trotterFormFactor_def, slaterMapEquiv_basis_det]
  congr 1; ext i j
  rw [Matrix.of_apply, Matrix.of_apply, trotterKernel_def, trotterOp_apply]

/-- **Ring-momentum Andréief expansion of `det [G_{δt}(ᾱ_i, γ̄_j)]` (`Eqs. 507–521`)**. -/
theorem freeGreen_det_eq_andreief_ring (L : ℝ) {n N : ℕ} (hL : 0 < L) (hn : 0 < n) (dt : ℝ)
    (α γ : Fin N → WaveletMode n) :
    ∑' m : {m : Fin N → ℤ // StrictMono m},
      (Matrix.of fun i j : Fin N ↦
        starRingEnd ℂ (overlapKernel L (ringMomentum L (m.1 j)) (α i))).det *
      (Matrix.of fun i j : Fin N ↦
        overlapKernel L (ringMomentum L (m.1 i)) (γ j)).det *
      Complex.exp (-Complex.I * (dt : ℂ) *
        (eigenstateEnergy (fun j ↦ ringMomentum L (m.1 j)) : ℂ)) =
    (Matrix.of fun i j : Fin N ↦ freeGreen L dt (α i) (γ j)).det := by
  let f : Fin N → ℤ → ℂ := fun i k ↦ starRingEnd ℂ (overlapKernel L (ringMomentum L k) (α i))
  let g : ℤ → Fin N → ℂ := fun k j ↦
    Complex.exp (-Complex.I * (dt : ℂ) * ((ringMomentum L k : ℂ) ^ 2)) *
      overlapKernel L (ringMomentum L k) (γ j)
  have hf : ∀ i : Fin N, Summable fun k : ℤ ↦ ‖f i k‖ ^ 2 := fun i ↦
    (summable_norm_overlapKernel_sq_ring hL hn (α i)).congr fun k ↦ by
      dsimp [f]; rw [Complex.norm_conj]
  have hg : ∀ j : Fin N, Summable fun k : ℤ ↦ ‖g k j‖ ^ 2 := fun j ↦
    (summable_norm_overlapKernel_sq_ring hL hn (γ j)).congr fun k ↦ by
      dsimp [g]
      have hn1 : ‖Complex.exp (-Complex.I * (dt : ℂ) * ((ringMomentum L k : ℂ) ^ 2))‖ = 1 := by
        rw [show -Complex.I * (dt : ℂ) * ((ringMomentum L k : ℂ) ^ 2) =
            -Complex.I * ((dt * ringMomentum L k ^ 2 : ℝ) : ℂ) by push_cast; ring]
        exact norm_cexp_neg_I_mul_real (dt * ringMomentum L k ^ 2)
      rw [norm_mul, hn1, one_mul]
  have htsum : ∑' m : {m : Fin N → ℤ // StrictMono m},
      (Matrix.of fun i j : Fin N ↦ f i (m.1 j)).det *
        (Matrix.of fun i j : Fin N ↦ g (m.1 i) j).det =
      (Matrix.of fun i j : Fin N ↦ ∑' k : ℤ, f i k * g k j).det :=
    andreief_ring f g hf hg
  have hterm (m : {m : Fin N → ℤ // StrictMono m}) :
      (Matrix.of fun i j : Fin N ↦
        starRingEnd ℂ (overlapKernel L (ringMomentum L (m.1 j)) (α i))).det *
      (Matrix.of fun i j : Fin N ↦
        overlapKernel L (ringMomentum L (m.1 i)) (γ j)).det *
      Complex.exp (-Complex.I * (dt : ℂ) *
        (eigenstateEnergy (fun j ↦ ringMomentum L (m.1 j)) : ℂ)) =
      (Matrix.of fun i j : Fin N ↦ f i (m.1 j)).det *
        (Matrix.of fun i j : Fin N ↦ g (m.1 i) j).det := by
    have hexp : Complex.exp (-Complex.I * (dt : ℂ) *
        (eigenstateEnergy (fun j ↦ ringMomentum L (m.1 j)) : ℂ)) =
        ∏ i : Fin N,
          Complex.exp (-Complex.I * (dt : ℂ) * ((ringMomentum L (m.1 i) : ℂ) ^ 2)) := by
      rw [eigenstateEnergy_apply, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
      refine Finset.prod_congr rfl fun i _ ↦ ?_; congr 1; push_cast; ring
    have hrow := det_mul_row_scale
      (Matrix.of fun i j : Fin N ↦ overlapKernel L (ringMomentum L (m.1 i)) (γ j))
      (fun i ↦ Complex.exp (-Complex.I * (dt : ℂ) * ((ringMomentum L (m.1 i) : ℂ) ^ 2)))
    rw [hexp, mul_assoc, mul_comm _ (∏ i : Fin N, _), ← hrow]
    rfl
  rw [tsum_congr hterm, htsum]
  congr 1; ext i j
  rw [Matrix.of_apply, Matrix.of_apply, freeGreen_def]
  exact tsum_congr fun k ↦ by dsimp [f, g]; ring

/-- **Trotter `m + 1` Andréief recurrence (`Eqs. 521–525`)**:
`F_{m+1}(ᾱ, β̄) = ∑'_{γ̄} det[G_{δt}(ᾱ_i, γ̄_j)] F_m(γ̄, β̄)`
times `exp(-i δt ∑_i v_{b(γ̄_i)}((m+1) δt))`. -/
theorem trotterFormFactor_succ_andreief (L : ℝ) {n N : ℕ} (hL : 0 < L) (hn : 0 < n)
    (v : ℝ → Fin n → ℝ) (dt : ℝ) (m : ℕ)
    (α β : {α : Fin N → WaveletMode n // StrictMono α}) :
    trotterFormFactor L hL hn v dt (m + 1) α β =
      ∑' γ : {γ : Fin N → WaveletMode n // StrictMono γ},
        (Matrix.of fun i j : Fin N ↦ freeGreen L dt (α.1 i) (γ.1 j)).det *
          trotterFormFactor L hL hn v dt m γ β *
          Complex.exp (-Complex.I * (dt : ℂ) *
            ∑ i : Fin N, (v (((m + 1 : ℕ) : ℝ) * dt) (γ.1 i).box : ℂ)) := by
  let f : Fin N → WaveletMode n → ℂ := fun i w ↦
    freeGreen L dt (α.1 i) w *
      Complex.exp (-Complex.I * ((dt * v (((m + 1 : ℕ) : ℝ) * dt) w.box : ℝ) : ℂ))
  let g : WaveletMode n → Fin N → ℂ := fun w j ↦
    trotterKernel L hL hn v dt m w (β.1 j)
  have hf : ∀ i : Fin N, Summable fun w : WaveletMode n ↦ ‖f i w‖ ^ 2 := fun i ↦
    (summable_norm_freeGreen_sq_right hL hn dt (α.1 i)).congr fun w ↦ by
      dsimp [f]; rw [norm_mul, norm_cexp_neg_I_mul_real, mul_one]
  have hg : ∀ j : Fin N, Summable fun w : WaveletMode n ↦ ‖g w j‖ ^ 2 := fun j ↦
    (lp_norm_sq_summable' (trotterOp L hL hn v dt m (waveletBasisVec (β.1 j)))).congr fun w ↦ by
      dsimp [g]; rw [trotterKernel_def, inner_waveletBasisVec_left]
  have hand := andreief_wavelet f g hf hg
  have hlhs : trotterFormFactor L hL hn v dt (m + 1) α β =
      (Matrix.of fun i j : Fin N ↦ ∑' w : WaveletMode n, f i w * g w j).det := by
    rw [trotterFormFactor_eq_det]
    congr 1; ext i j
    rw [Matrix.of_apply, Matrix.of_apply, trotterKernel_succ]
  rw [hlhs, ← hand]
  refine tsum_congr fun γ ↦ ?_
  have hexp : Complex.exp (-Complex.I * (dt : ℂ) *
      ∑ i : Fin N, (v (((m + 1 : ℕ) : ℝ) * dt) (γ.1 i).box : ℂ)) =
      ∏ j : Fin N, Complex.exp (-Complex.I *
        ((dt * v (((m + 1 : ℕ) : ℝ) * dt) (γ.1 j).box : ℝ) : ℂ)) := by
    rw [Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_; congr 1; push_cast; ring
  have hcol := det_mul_col_scale
    (Matrix.of fun i j : Fin N ↦ freeGreen L dt (α.1 i) (γ.1 j))
    (fun j ↦ Complex.exp (-Complex.I *
      ((dt * v (((m + 1 : ℕ) : ℝ) * dt) (γ.1 j).box : ℝ) : ℂ)))
  rw [trotterFormFactor_eq_det, hexp, mul_right_comm, ← hcol]
  rfl

/-- **Trotter `N`-particle convergence (`Eq. 494`)**: for continuous `v : ℝ → Fin n → ℝ`,
`F_T(ᾱ, β̄)` with `δt = t / T` converges to `det_{i,j} ψ_t(ᾱ_i, β̄_j)` as `T → ∞`. -/
theorem tendsto_trotterFormFactor_eq_det (L : ℝ) {n N : ℕ} (hL : 0 < L) (hn : 0 < n)
    {v : ℝ → Fin n → ℝ} (hv : Continuous v) (t : ℝ)
    (α β : {α : Fin N → WaveletMode n // StrictMono α}) :
    Filter.Tendsto (fun T : ℕ ↦ trotterFormFactor L hL hn v (t / (T : ℝ)) T α β)
      Filter.atTop (𝓝 ((Matrix.of fun i j : Fin N ↦
        dressedPsi L hL hn hv t (α.1 i) (β.1 j)).det)) := by
  have hT_bd : ∀ T : ℕ, ‖trotterOp L hL hn v (t / (T : ℝ)) T‖ ≤ 1 := fun T ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ ↦ by
      rw [trotterOp_apply, LinearIsometryEquiv.norm_map, one_mul]
  have hlim_bd :
      ‖(dressedPsiOp L hL hn hv t).toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 :=
    (dressedPsiOp L hL hn hv t).toLinearIsometry.norm_toContinuousLinearMap_le
  have hstrong : ∀ x : WaveletSpace n,
      Filter.Tendsto (fun T : ℕ ↦ trotterOp L hL hn v (t / (T : ℝ)) T x)
        Filter.atTop (𝓝 ((dressedPsiOp L hL hn hv t).toContinuousLinearEquiv.toContinuousLinearMap
          x)) :=
    fun x ↦ tendsto_trotterOp_apply L hL hn hv t x
  have hslater := tendsto_slaterMap_of_strong (N := N) hT_bd hlim_bd hstrong (slaterBasis n N β)
  have hinner := ((innerSL ℂ (slaterBasis n N α)).continuous.tendsto _).comp hslater
  have hfun : (fun T : ℕ ↦ innerSL ℂ (slaterBasis n N α)
      (slaterMap (N := N) (trotterOp L hL hn v (t / (T : ℝ)) T) (slaterBasis n N β))) =
      fun T : ℕ ↦ trotterFormFactor L hL hn v (t / (T : ℝ)) T α β := by
    funext T
    have heq : trotterOp L hL hn v (t / (T : ℝ)) T =
        (trotterEquiv L hL hn v (t / (T : ℝ)) T).toContinuousLinearEquiv.toContinuousLinearMap :=
      ContinuousLinearMap.ext fun ψ ↦ trotterOp_apply L hL hn v (t / (T : ℝ)) T ψ
    rw [innerSL_apply_apply, heq, ← slaterMapEquiv_apply, trotterFormFactor_def]
  have hlim : innerSL ℂ (slaterBasis n N α)
      (slaterMap (N := N)
        (dressedPsiOp L hL hn hv t).toContinuousLinearEquiv.toContinuousLinearMap
        (slaterBasis n N β)) =
      (Matrix.of fun i j : Fin N ↦ dressedPsi L hL hn hv t (α.1 i) (β.1 j)).det := by
    rw [innerSL_apply_apply, ← slaterMapEquiv_apply, slaterMapEquiv_basis_det]
    congr 1; ext i j
    rw [Matrix.of_apply, Matrix.of_apply, dressedPsi_def]
  simpa only [Function.comp_def, hfun, hlim] using hinner

/-! ### 3. Theorem 1 (`\label{eith}`, Eqs. 470–490) and `v = 0` Consistency -/

/-- Unitary `N`-particle time-evolution operator `U(t)` on `SlaterSector n N` (`Theorem 1`). -/
def evolutionSlaterOp (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n) {v : ℝ → Fin n → ℝ}
    (hv : Continuous v) (t : ℝ) (N : ℕ) : SlaterSector n N ≃ₗᵢ[ℂ] SlaterSector n N :=
  slaterMapEquiv (N := N) (dressedPsiOp L hL hn hv t)

theorem evolutionSlaterOp_def (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n) {v : ℝ → Fin n → ℝ}
    (hv : Continuous v) (t : ℝ) (N : ℕ) :
    evolutionSlaterOp L hL hn hv t N = slaterMapEquiv (N := N) (dressedPsiOp L hL hn hv t) := by
  rfl

@[simp]
theorem evolutionSlaterOp_apply (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n) {v : ℝ → Fin n → ℝ}
    (hv : Continuous v) (t : ℝ) (N : ℕ) (Ψ : SlaterSector n N) :
    evolutionSlaterOp L hL hn hv t N Ψ =
      slaterMapEquiv (N := N) (dressedPsiOp L hL hn hv t) Ψ := by
  rfl

@[simp]
theorem evolutionSlaterOp_zero (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n) {v : ℝ → Fin n → ℝ}
    (hv : Continuous v) (N : ℕ) :
    evolutionSlaterOp L hL hn hv 0 N = LinearIsometryEquiv.refl ℂ (SlaterSector n N) := by
  rw [evolutionSlaterOp_def, dressedPsiOp_zero, slaterMapEquiv_refl]

theorem evolutionSlaterOp_symm_of_const (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n)
    {v : ℝ → Fin n → ℝ} (hv : Continuous v) (hconst : ∀ s : ℝ, v s = v 0) (t : ℝ) (N : ℕ) :
    (evolutionSlaterOp L hL hn hv t N).symm = evolutionSlaterOp L hL hn hv (-t) N := by
  rw [evolutionSlaterOp_def, evolutionSlaterOp_def, slaterMapEquiv_symm,
    dressedPsiOp_symm_of_const L hL hn hv hconst t]

/-- **Theorem 1 (`\label{eith}`, Eq. 470)**: exact determinant formula for the form factor of
`U(t)` between two `N`-particle wavelet states. -/
theorem theorem_formFactor_evolution (L : ℝ) {n N : ℕ} (hL : 0 < L) (hn : 0 < n)
    {v : ℝ → Fin n → ℝ} (hv : Continuous v) (t : ℝ)
    (α β : {α : Fin N → WaveletMode n // StrictMono α}) :
    ⟪slaterBasis n N α, evolutionSlaterOp L hL hn hv t N (slaterBasis n N β)⟫_ℂ =
      (Matrix.of fun i j : Fin N ↦ dressedPsi L hL hn hv t (α.1 i) (β.1 j)).det := by
  rw [evolutionSlaterOp_apply, slaterMapEquiv_basis_det]
  congr 1; ext i j
  rw [Matrix.of_apply, Matrix.of_apply, dressedPsi_def]

/-- Girardeau-aligned bosonic wavelet state `(-1)^{crossBoxPairCount α} |ᾱ⟩` in
`BosonFockSpace L`. -/
def fockSignedWaveletState (L : ℝ) {n N : ℕ} (α : Fin N → WaveletMode n) : BosonFockSpace L :=
  ((-1 : ℂ) ^ crossBoxPairCount α) • fockWaveletState L α

theorem fockSignedWaveletState_def (L : ℝ) {n N : ℕ} (α : Fin N → WaveletMode n) :
    fockSignedWaveletState L α = ((-1 : ℂ) ^ crossBoxPairCount α) • fockWaveletState L α := by rfl

/-- Unsigned Lemma 1 overlap determinant for `fockSignedWaveletState` in `BosonFockSpace L`. -/
theorem inner_fockEigenstate_fockSignedWaveletState {L : ℝ} (hL : 0 < L) {n N : ℕ} (hn : 0 < n)
    (m : Fin N → ℤ) {α : Fin N → WaveletMode n} (hα : StrictMono α) :
    ⟪fockEigenstate L m, fockSignedWaveletState L α⟫_ℂ =
      (Matrix.of fun j k : Fin N ↦ overlapKernel L (ringMomentum L (m j)) (α k)).det := by
  rw [fockSignedWaveletState_def, inner_smul_right, inner_fockEigenstate_fockWaveletState_eq,
    bosonInner_eigenstateWave_waveletStateWave hL hn m hα, ← mul_assoc, ← pow_add, ← two_mul,
    pow_mul]
  norm_num

/-- Particle-number mismatch vanishing between `fockEigenstate` and `fockSignedWaveletState`. -/
theorem inner_fockEigenstate_fockSignedWaveletState_of_ne (L : ℝ) {n N₁ N₂ : ℕ} (hN : N₁ ≠ N₂)
    (m : Fin N₁ → ℤ) (α : Fin N₂ → WaveletMode n) :
    ⟪fockEigenstate L m, fockSignedWaveletState L α⟫_ℂ = 0 := by
  rw [fockSignedWaveletState_def, inner_smul_right,
    inner_fockEigenstate_fockWaveletState_of_ne L hN m α, mul_zero]

/-- **`v = 0` consistency**: when the box potential vanishes identically, the interaction-picture
propagator `tildePsiOp` is the identity. -/
theorem tildePsiOp_zero_potential (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n) (t : ℝ) :
    tildePsiOp L hL hn (v := fun _ _ ↦ 0) continuous_const t =
      LinearIsometryEquiv.refl ℂ (WaveletSpace n) := by
  have h0 : tildePsiOp L hL hn (v := fun _ _ ↦ 0) continuous_const 0 =
      LinearIsometryEquiv.refl ℂ (WaveletSpace n) := by
    have hd0 := dressedPsiOp_zero L hL hn (v := fun _ _ ↦ 0) continuous_const
    rw [dressedPsiOp_def, freeWaveletOp_zero, LinearIsometryEquiv.trans_refl] at hd0
    exact hd0
  refine LinearIsometryEquiv.ext fun ψ ↦ ?_
  have hd (τ : ℝ) : HasDerivAt
      (fun s ↦ tildePsiOp L hL hn (v := fun _ _ ↦ 0) continuous_const s ψ) 0 τ := by
    have hd0 := hasDerivAt_tildePsiOp_apply L hL hn (v := fun _ _ ↦ 0) continuous_const ψ τ
    refine hd0.congr_deriv ?_
    have hpot : boxPotentialOp (n := n) (fun _ _ ↦ (0 : ℝ)) τ = 0 := by
      ext φ w; simp
    rw [interactionOp_apply, hpot, zero_apply, map_zero, smul_zero]
  have hconst := is_const_of_deriv_eq_zero (fun τ ↦ (hd τ).differentiableAt)
    (fun τ ↦ (hd τ).deriv) t 0
  rw [hconst, h0]

/-- **`v = 0` consistency**: when `v = 0`, `dressedPsiOp` reduces to `freeWaveletOp`. -/
theorem dressedPsiOp_zero_potential (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n) (t : ℝ) :
    dressedPsiOp L hL hn (v := fun _ _ ↦ 0) continuous_const t = freeWaveletOp L hL hn t := by
  rw [dressedPsiOp_def, tildePsiOp_zero_potential L hL hn t, LinearIsometryEquiv.refl_trans]

/-- **`v = 0` consistency**: when `v = 0`, `dressedPsi` reduces to `freeGreen`. -/
theorem dressedPsi_zero_potential (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n) (t : ℝ)
    (u w : WaveletMode n) :
    dressedPsi L hL hn (v := fun _ _ ↦ 0) continuous_const t u w = freeGreen L t u w := by
  rw [dressedPsi_def, dressedPsiOp_zero_potential, inner_basis_freeWaveletOp_basis]

private lemma tsum_overlapKernel_mul_freeGreen {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n) (t : ℝ)
    (m : ℤ) (w : WaveletMode n) :
    ∑' γ : WaveletMode n, overlapKernel L (ringMomentum L m) γ * freeGreen L t γ w =
      Complex.exp (-Complex.I * (t : ℂ) * ((ringMomentum L m : ℂ) ^ 2)) *
        overlapKernel L (ringMomentum L m) w := by
  have heq : (overlapIsometryEquiv hL hn (freeWaveletOp L hL hn t (waveletBasisVec w))) m =
      Complex.exp (-Complex.I * (t : ℂ) * ((ringMomentum L m : ℂ) ^ 2)) *
        overlapKernel L (ringMomentum L m) w := by
    rw [freeWaveletOp_def, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.apply_symm_apply, freeRingPhaseEquiv_apply, overlapIsometryEquiv_apply,
      tsum_eq_single w fun γ hγ ↦ by rw [waveletBasisVec_apply, ite_eq_right_iff.mpr fun h ↦
        (hγ h).elim, mul_zero], waveletBasisVec_apply, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
      mul_one]
  rw [← heq, overlapIsometryEquiv_apply]
  exact tsum_congr fun γ ↦ by rw [freeWaveletOp_basis_apply]

/-- **`v = 0` Hamiltonian consistency**: expanding the free evolution of a Girardeau-aligned
wavelet state against an `N`-particle ring eigenstate `|λ̄⟩` reproduces the exact phase factor
`e^{-i t E(λ̄)} ⟨λ̄ | ᾱ⟩`. -/
theorem tsum_fockEigenstate_freeEvolution (L : ℝ) {n N : ℕ} (hL : 0 < L) (hn : 0 < n) (t : ℝ)
    (m : Fin N → ℤ) (α : {α : Fin N → WaveletMode n // StrictMono α}) :
    ∑' β : {β : Fin N → WaveletMode n // StrictMono β},
      ⟪fockEigenstate L m, fockSignedWaveletState L β.1⟫_ℂ *
        ⟪slaterBasis n N β,
          evolutionSlaterOp L hL hn (v := fun _ _ ↦ 0) continuous_const t N
            (slaterBasis n N α)⟫_ℂ =
      Complex.exp (-Complex.I * (t : ℂ) *
          (eigenstateEnergy (fun j ↦ ringMomentum L (m j)) : ℂ)) *
        ⟪fockEigenstate L m, fockSignedWaveletState L α.1⟫_ℂ := by
  let f : Fin N → WaveletMode n → ℂ := fun i w ↦ overlapKernel L (ringMomentum L (m i)) w
  let g : WaveletMode n → Fin N → ℂ := fun w j ↦ freeGreen L t w (α.1 j)
  have hf : ∀ i : Fin N, Summable fun w : WaveletMode n ↦ ‖f i w‖ ^ 2 := fun i ↦
    summable_norm_overlapKernel_sq_wavelet hL hn (m i)
  have hg : ∀ j : Fin N, Summable fun w : WaveletMode n ↦ ‖g w j‖ ^ 2 := fun j ↦
    summable_norm_freeGreen_sq_left hL hn t (α.1 j)
  have htsum : ∑' β : {β : Fin N → WaveletMode n // StrictMono β},
      ⟪fockEigenstate L m, fockSignedWaveletState L β.1⟫_ℂ *
        ⟪slaterBasis n N β,
          evolutionSlaterOp L hL hn (v := fun _ _ ↦ 0) continuous_const t N
            (slaterBasis n N α)⟫_ℂ =
      (Matrix.of fun i j : Fin N ↦ ∑' w : WaveletMode n, f i w * g w j).det := by
    rw [← andreief_wavelet f g hf hg]
    refine tsum_congr fun β ↦ ?_
    rw [inner_fockEigenstate_fockSignedWaveletState hL hn m β.2, theorem_formFactor_evolution]
    simp_rw [dressedPsi_zero_potential]
    rfl
  rw [htsum, inner_fockEigenstate_fockSignedWaveletState hL hn m α.2]
  have hmat : (Matrix.of fun i j : Fin N ↦ ∑' w : WaveletMode n, f i w * g w j) =
      Matrix.of fun i j : Fin N ↦
        Complex.exp (-Complex.I * (t : ℂ) * ((ringMomentum L (m i) : ℂ) ^ 2)) *
          overlapKernel L (ringMomentum L (m i)) (α.1 j) := by
    ext i j
    rw [Matrix.of_apply, Matrix.of_apply]
    exact tsum_overlapKernel_mul_freeGreen hL hn t (m i) (α.1 j)
  have hrow := det_mul_row_scale (Matrix.of fun i j : Fin N ↦
      overlapKernel L (ringMomentum L (m i)) (α.1 j))
    (fun i ↦ Complex.exp (-Complex.I * (t : ℂ) * ((ringMomentum L (m i) : ℂ) ^ 2)))
  simp only [Matrix.of_apply] at hrow
  rw [hmat, hrow]
  congr 1
  rw [eigenstateEnergy_apply, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; congr 1; push_cast; ring

/-! ### 4. Wavelet Expectation Expansion (`\label{timeout}`, Eq. 396) -/

/-- **Wavelet expectation expansion (`\label{timeout}`, Eq. 396, time-dependent potential)**:
for any bounded observable `O` on `SlaterSector n N` and `Ψ = U(t) |ᾱ⟩`,
`⟨Ψ | O | Ψ⟩ = ∑'_β ⟨ᾱ | U(t)⁻¹ | β̄⟩ ∑'_γ ⟨β̄ | O | γ̄⟩ ⟨γ̄ | U(t) | ᾱ⟩`. -/
theorem expectation_wavelet_expansion (L : ℝ) {n N : ℕ} (hL : 0 < L) (hn : 0 < n)
    {v : ℝ → Fin n → ℝ} (hv : Continuous v) (t : ℝ)
    (α : {α : Fin N → WaveletMode n // StrictMono α})
    (O : SlaterSector n N →L[ℂ] SlaterSector n N) :
    let Ψ := evolutionSlaterOp L hL hn hv t N (slaterBasis n N α)
    ⟪Ψ, O Ψ⟫_ℂ =
      ∑' β : {α : Fin N → WaveletMode n // StrictMono α},
        ⟪slaterBasis n N α, (evolutionSlaterOp L hL hn hv t N).symm (slaterBasis n N β)⟫_ℂ *
          ∑' γ : {α : Fin N → WaveletMode n // StrictMono α},
            ⟪slaterBasis n N β, O (slaterBasis n N γ)⟫_ℂ *
              ⟪slaterBasis n N γ, evolutionSlaterOp L hL hn hv t N (slaterBasis n N α)⟫_ℂ := by
  intro Ψ
  rw [← ((slaterBasis n N).hasSum_inner_mul_inner Ψ (O Ψ)).tsum_eq]
  refine tsum_congr fun β ↦ ?_
  have h1 : ⟪Ψ, slaterBasis n N β⟫_ℂ =
      ⟪slaterBasis n N α, (evolutionSlaterOp L hL hn hv t N).symm (slaterBasis n N β)⟫_ℂ := by
    symm
    simpa only [Ψ, LinearIsometryEquiv.symm_apply_apply] using
      (evolutionSlaterOp L hL hn hv t N).symm.inner_map_map Ψ (slaterBasis n N β)
  have h2 : ⟪slaterBasis n N β, O Ψ⟫_ℂ =
      ∑' γ : {α : Fin N → WaveletMode n // StrictMono α},
        ⟪slaterBasis n N β, O (slaterBasis n N γ)⟫_ℂ *
          ⟪slaterBasis n N γ, Ψ⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left,
      ← ((slaterBasis n N).hasSum_inner_mul_inner (O.adjoint (slaterBasis n N β)) Ψ).tsum_eq]
    exact tsum_congr fun γ ↦ by rw [ContinuousLinearMap.adjoint_inner_left]
  rw [h1, h2]

/-- **Wavelet expectation expansion (`\label{timeout}`, Eq. 396, time-independent potential)**:
when `v(s) = v(0)` is constant in time, `U(t)⁻¹ = U(-t)` and `Eq. 396` holds verbatim. -/
theorem expectation_wavelet_expansion_of_const (L : ℝ) {n N : ℕ} (hL : 0 < L) (hn : 0 < n)
    {v : ℝ → Fin n → ℝ} (hv : Continuous v) (hconst : ∀ s : ℝ, v s = v 0) (t : ℝ)
    (α : {α : Fin N → WaveletMode n // StrictMono α})
    (O : SlaterSector n N →L[ℂ] SlaterSector n N) :
    let Ψ := evolutionSlaterOp L hL hn hv t N (slaterBasis n N α)
    ⟪Ψ, O Ψ⟫_ℂ =
      ∑' β : {α : Fin N → WaveletMode n // StrictMono α},
        ⟪slaterBasis n N α, evolutionSlaterOp L hL hn hv (-t) N (slaterBasis n N β)⟫_ℂ *
          ∑' γ : {α : Fin N → WaveletMode n // StrictMono α},
            ⟪slaterBasis n N β, O (slaterBasis n N γ)⟫_ℂ *
              ⟪slaterBasis n N γ, evolutionSlaterOp L hL hn hv t N (slaterBasis n N α)⟫_ℂ := by
  simpa only [evolutionSlaterOp_symm_of_const L hL hn hv hconst t N] using
    expectation_wavelet_expansion L hL hn hv t α O

/-! ### 5. Non-Differentiability of `freeGreen` at `t = 0` (L575) and `N = 2` Witness -/

private lemma norm_overlapKernel_unit (m : ℤ) :
    ‖overlapKernel 1 (ringMomentum 1 m) (⟨0, 0⟩ : WaveletMode 1)‖ ^ 2 =
      4 / (Real.pi * (2 * (m : ℝ) + 1)) ^ 2 := by
  have hlam : ringMomentum 1 m = Real.pi * (2 * (m : ℝ) + 1) := by
    rw [ringMomentum_apply]; ring
  have hexp : Complex.exp (Complex.I * (ringMomentum 1 m : ℂ)) = -1 := by
    rw [hlam]
    have harg : Complex.I * ((Real.pi * (2 * (m : ℝ) + 1) : ℝ) : ℂ) =
        Complex.I * Real.pi + (m : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, mul_comm,
      Complex.exp_pi_mul_I]
  rw [overlapKernel_apply, modeMomentum_apply, boxMomentum_apply, boxIndex_apply]
  simp only [Fin.val_zero, zero_add, Int.cast_zero, mul_zero, Complex.ofReal_zero,
    sub_zero, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, mul_one, div_one]
  rw [hexp, show (1 : ℂ) - (-1) = 2 by ring, norm_mul, norm_mul, Complex.norm_I, one_mul,
    norm_div, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    show ‖Complex.exp (-Complex.I * (ringMomentum 1 m : ℂ))‖ = 1 from
      norm_cexp_neg_I_mul_real (ringMomentum 1 m), mul_one, div_pow, sq_abs, hlam]
  norm_num

private lemma freeGreen_unit_re (t : ℝ) :
    (freeGreen 1 t (⟨0, 0⟩ : WaveletMode 1) ⟨0, 0⟩).re =
      ∑' m : ℤ, (4 / (Real.pi * (2 * (m : ℝ) + 1)) ^ 2) *
        Real.cos (t * (Real.pi * (2 * (m : ℝ) + 1)) ^ 2) := by
  let u : WaveletMode 1 := ⟨0, 0⟩
  have hterm (m : ℤ) :
      starRingEnd ℂ (overlapKernel 1 (ringMomentum 1 m) u) *
          overlapKernel 1 (ringMomentum 1 m) u *
          Complex.exp (-Complex.I * (t : ℂ) * ((ringMomentum 1 m : ℂ) ^ 2)) =
        ((4 / (Real.pi * (2 * (m : ℝ) + 1)) ^ 2 : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((t * (Real.pi * (2 * (m : ℝ) + 1)) ^ 2 : ℝ) : ℂ)) := by
    have hlam : ringMomentum 1 m = Real.pi * (2 * (m : ℝ) + 1) := by
      rw [ringMomentum_apply]; ring
    have hconj : starRingEnd ℂ (overlapKernel 1 (ringMomentum 1 m) u) *
        overlapKernel 1 (ringMomentum 1 m) u =
        ((4 / (Real.pi * (2 * (m : ℝ) + 1)) ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_overlapKernel_unit]
    rw [hconj]; congr 2; rw [hlam]; push_cast; ring
  have hsum_sq : Summable fun m : ℤ ↦ 4 / (Real.pi * (2 * (m : ℝ) + 1)) ^ 2 :=
    (summable_norm_overlapKernel_sq_ring zero_lt_one zero_lt_one u).congr fun m ↦
      norm_overlapKernel_unit m
  have hsumC : Summable fun m : ℤ ↦
      ((4 / (Real.pi * (2 * (m : ℝ) + 1)) ^ 2 : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((t * (Real.pi * (2 * (m : ℝ) + 1)) ^ 2 : ℝ) : ℂ)) :=
    .of_norm_bounded hsum_sq fun m ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        norm_cexp_neg_I_mul_real, mul_one]
  rw [freeGreen_def, tsum_congr hterm, ← Complex.reCLM_apply, Complex.reCLM.map_tsum hsumC]
  refine tsum_congr fun m ↦ ?_
  rw [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, show -Complex.I * ((t * (Real.pi * (2 * (m : ℝ) + 1)) ^ 2 : ℝ) : ℂ) =
      ((-(t * (Real.pi * (2 * (m : ℝ) + 1)) ^ 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg]

private lemma one_sub_freeGreen_unit_re_ge (K : ℕ) (hK : 1 ≤ K) :
    let tK : ℝ := 1 / (Real.pi * (4 * (K : ℝ) + 1) ^ 2)
    (32 / (25 * Real.pi)) * (K : ℝ) ≤
      (1 - (freeGreen 1 tK (⟨0, 0⟩ : WaveletMode 1) ⟨0, 0⟩).re) / tK := by
  intro tK
  let u : WaveletMode 1 := ⟨0, 0⟩
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have htKpos : 0 < tK := by dsimp [tK]; positivity
  have hsum_sq : Summable fun m : ℤ ↦ 4 / (Real.pi * (2 * (m : ℝ) + 1)) ^ 2 :=
    (summable_norm_overlapKernel_sq_ring zero_lt_one zero_lt_one u).congr fun m ↦
      norm_overlapKernel_unit m
  have hsum_cos : Summable fun m : ℤ ↦
      (4 / (Real.pi * (2 * (m : ℝ) + 1)) ^ 2) *
        Real.cos (tK * (Real.pi * (2 * (m : ℝ) + 1)) ^ 2) :=
    .of_norm_bounded hsum_sq fun m ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have h1 : (∑' m : ℤ, 4 / (Real.pi * (2 * (m : ℝ) + 1)) ^ 2) = 1 := by
    have h0 := freeGreen_unit_re 0
    rw [freeGreen_zero zero_lt_one zero_lt_one u u, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
      Complex.one_re] at h0
    simpa using h0.symm
  have hdiff : 1 - (freeGreen 1 tK u u).re =
      ∑' m : ℤ, (4 / (Real.pi * (2 * (m : ℝ) + 1)) ^ 2) *
        (1 - Real.cos (tK * (Real.pi * (2 * (m : ℝ) + 1)) ^ 2)) := by
    have hre : (freeGreen 1 tK u u).re =
        ∑' m : ℤ, (4 / (Real.pi * (2 * (m : ℝ) + 1)) ^ 2) *
          Real.cos (tK * (Real.pi * (2 * (m : ℝ) + 1)) ^ 2) := freeGreen_unit_re tK
    calc 1 - (freeGreen 1 tK u u).re
        = (∑' m : ℤ, 4 / (Real.pi * (2 * (m : ℝ) + 1)) ^ 2) -
            (∑' m : ℤ, (4 / (Real.pi * (2 * (m : ℝ) + 1)) ^ 2) *
              Real.cos (tK * (Real.pi * (2 * (m : ℝ) + 1)) ^ 2)) := by rw [h1, hre]
      _ = ∑' m : ℤ, (4 / (Real.pi * (2 * (m : ℝ) + 1)) ^ 2 -
            (4 / (Real.pi * (2 * (m : ℝ) + 1)) ^ 2) *
              Real.cos (tK * (Real.pi * (2 * (m : ℝ) + 1)) ^ 2)) :=
            (hsum_sq.tsum_sub hsum_cos).symm
      _ = ∑' m : ℤ, (4 / (Real.pi * (2 * (m : ℝ) + 1)) ^ 2) *
            (1 - Real.cos (tK * (Real.pi * (2 * (m : ℝ) + 1)) ^ 2)) :=
            tsum_congr fun m ↦ by ring
  have hsum_diff : Summable fun m : ℤ ↦
      (4 / (Real.pi * (2 * (m : ℝ) + 1)) ^ 2) *
        (1 - Real.cos (tK * (Real.pi * (2 * (m : ℝ) + 1)) ^ 2)) :=
    (hsum_sq.sub hsum_cos).congr fun m ↦ by ring
  have hnonneg : ∀ m : ℤ, 0 ≤ (4 / (Real.pi * (2 * (m : ℝ) + 1)) ^ 2) *
      (1 - Real.cos (tK * (Real.pi * (2 * (m : ℝ) + 1)) ^ 2)) := fun m ↦
    mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one _))
  let S : Finset ℤ := (Finset.Ico K (2 * K)).image (Int.ofNat)
  have hle_tsum : ∑ m ∈ S, (4 / (Real.pi * (2 * (m : ℝ) + 1)) ^ 2) *
      (1 - Real.cos (tK * (Real.pi * (2 * (m : ℝ) + 1)) ^ 2)) ≤
      1 - (freeGreen 1 tK u u).re := by
    rw [hdiff]; exact hsum_diff.sum_le_tsum S fun m _ ↦ hnonneg m
  have hS_lb : (32 / (25 * Real.pi)) * (K : ℝ) * tK ≤
      ∑ m ∈ S, (4 / (Real.pi * (2 * (m : ℝ) + 1)) ^ 2) *
        (1 - Real.cos (tK * (Real.pi * (2 * (m : ℝ) + 1)) ^ 2)) := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Int.ofNat.inj h)]
    have hterm_lb : ∀ m ∈ Finset.Ico K (2 * K),
        (32 / (25 * Real.pi)) * tK ≤
          (4 / (Real.pi * (2 * ((Int.ofNat m : ℤ) : ℝ) + 1)) ^ 2) *
            (1 - Real.cos (tK * (Real.pi * (2 * ((Int.ofNat m : ℤ) : ℝ) + 1)) ^ 2)) := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      have hm_lo : (K : ℝ) ≤ m := by exact_mod_cast hm.1
      have hm_hi : (m : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast hm.2.le
      set lam : ℝ := Real.pi * (2 * (m : ℝ) + 1)
      have hlam_pos : 0 < lam := by dsimp [lam]; positivity
      have hratio_le : 2 * (m : ℝ) + 1 ≤ 4 * (K : ℝ) + 1 := by linarith
      have hy_nonneg : 0 ≤ tK * lam ^ 2 / 2 := by positivity
      have hy_le : tK * lam ^ 2 / 2 ≤ Real.pi / 2 := by
        dsimp [tK, lam]
        have hsq : (2 * (m : ℝ) + 1) ^ 2 ≤ (4 * (K : ℝ) + 1) ^ 2 := by nlinarith
        have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
        have hden : (0 : ℝ) < (4 * (K : ℝ) + 1) ^ 2 := by positivity
        rw [div_mul_eq_mul_div, div_div, div_le_div_iff₀ (by positivity) two_pos]
        nlinarith [sq_nonneg Real.pi]
      have hsin : (2 / Real.pi) * (tK * lam ^ 2 / 2) ≤ Real.sin (tK * lam ^ 2 / 2) :=
        Real.mul_le_sin hy_nonneg hy_le
      have hsin' : tK * lam ^ 2 / Real.pi ≤ Real.sin (tK * lam ^ 2 / 2) := by
        refine le_trans ?_ hsin
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [hpi]; rfl
      have hcos_eq : 1 - Real.cos (tK * lam ^ 2) = 2 * Real.sin (tK * lam ^ 2 / 2) ^ 2 := by
        have h2 := Real.cos_two_mul' (tK * lam ^ 2 / 2)
        rw [show 2 * (tK * lam ^ 2 / 2) = tK * lam ^ 2 by ring] at h2
        linarith [Real.sin_sq_add_cos_sq (tK * lam ^ 2 / 2)]
      have hcos_lb : 2 * (tK * lam ^ 2 / Real.pi) ^ 2 ≤ 1 - Real.cos (tK * lam ^ 2) := by
        rw [hcos_eq]
        have hsq := mul_self_le_mul_self (by positivity) hsin'
        linarith [sq (tK * lam ^ 2 / Real.pi), sq (Real.sin (tK * lam ^ 2 / 2))]
      have hterm1 : (4 / lam ^ 2) * (2 * (tK * lam ^ 2 / Real.pi) ^ 2) ≤
          (4 / lam ^ 2) * (1 - Real.cos (tK * lam ^ 2)) :=
        mul_le_mul_of_nonneg_left hcos_lb (by positivity)
      have hsimp : (4 / lam ^ 2) * (2 * (tK * lam ^ 2 / Real.pi) ^ 2) =
          (8 / Real.pi) * ((2 * (m : ℝ) + 1) ^ 2 / (4 * (K : ℝ) + 1) ^ 2) * tK := by
        have hlam_ne : lam ≠ 0 := hlam_pos.ne'
        have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
        have hden_ne : (4 * (K : ℝ) + 1) ^ 2 ≠ 0 := by positivity
        dsimp [tK, lam]; field_simp [hlam_ne, hpi_ne, hden_ne]; ring
      have hrat_lb : (4 : ℝ) / 25 ≤ (2 * (m : ℝ) + 1) ^ 2 / (4 * (K : ℝ) + 1) ^ 2 := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
        nlinarith
      have hterm2 : (32 / (25 * Real.pi)) * tK ≤
          (8 / Real.pi) * ((2 * (m : ℝ) + 1) ^ 2 / (4 * (K : ℝ) + 1) ^ 2) * tK := by
        have hmul := mul_le_mul_of_nonneg_left hrat_lb (by positivity : 0 ≤ (8 / Real.pi))
        have hmul' := mul_le_mul_of_nonneg_right hmul htKpos.le
        linarith [show (8 / Real.pi) * ((4 : ℝ) / 25) * tK = (32 / (25 * Real.pi)) * tK by ring]
      simpa only [Int.ofNat_eq_natCast, Int.cast_natCast, lam] using
        hterm2.trans (hsimp ▸ hterm1)
    have hcard : ((Finset.Ico K (2 * K)).card : ℝ) = K := by
      rw [Nat.card_Ico, show 2 * K - K = K by omega]
    calc (32 / (25 * Real.pi)) * (K : ℝ) * tK
        = ∑ _ ∈ Finset.Ico K (2 * K), (32 / (25 * Real.pi)) * tK := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
      _ ≤ ∑ m ∈ Finset.Ico K (2 * K),
            (4 / (Real.pi * (2 * ((Int.ofNat m : ℤ) : ℝ) + 1)) ^ 2) *
              (1 - Real.cos (tK * (Real.pi * (2 * ((Int.ofNat m : ℤ) : ℝ) + 1)) ^ 2)) :=
            Finset.sum_le_sum hterm_lb
  exact (le_div_iff₀ htKpos).mpr (hS_lb.trans hle_tsum)

/-- **Non-differentiability remark (`main.tex` L575)**: the free Green's function
`t ↦ G_t(u, u)` is not differentiable at `t = 0` (`L = 1, n = 1, u = ⟨0, 0⟩`), because
`(1 - Re G_t(u, u)) / t` diverges as `t → 0+`. -/
theorem not_differentiableAt_freeGreen_zero :
    ¬ DifferentiableAt ℝ (fun t : ℝ ↦ freeGreen 1 t (⟨0, 0⟩ : WaveletMode 1) ⟨0, 0⟩) 0 := by
  intro hdiff
  let f : ℝ → ℝ := fun t ↦ (freeGreen 1 t (⟨0, 0⟩ : WaveletMode 1) ⟨0, 0⟩).re
  have hf : DifferentiableAt ℝ f 0 :=
    Complex.reCLM.differentiableAt.comp 0 hdiff
  have hslope : Filter.Tendsto (fun t : ℝ ↦ (f t - f 0) / t) (𝓝[≠] (0 : ℝ)) (𝓝 (deriv f 0)) := by
    have h0 := hasDerivAt_iff_tendsto_slope.mp hf.hasDerivAt
    exact h0.congr fun t ↦ by rw [slope_def_field, sub_zero]
  let tSeq : ℕ → ℝ := fun K ↦ 1 / (Real.pi * (4 * (K : ℝ) + 1) ^ 2)
  have htSeq_pos : ∀ K : ℕ, 0 < tSeq K := fun K ↦ by dsimp [tSeq]; positivity
  have htSeq_zero : Filter.Tendsto tSeq Filter.atTop (𝓝 (0 : ℝ)) := by
    have hden : Filter.Tendsto (fun K : ℕ ↦ Real.pi * (4 * (K : ℝ) + 1) ^ 2)
        Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop.mpr fun B ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (max (B / Real.pi) 0)
      refine Filter.eventually_atTop.mpr ⟨N, fun K hK ↦ ?_⟩
      have hK1 : max (B / Real.pi) 0 < (K : ℝ) := hN.trans_le (Nat.cast_le.mpr hK)
      have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      have hsq : B / Real.pi ≤ (4 * (K : ℝ) + 1) ^ 2 := by nlinarith [le_max_left (B / Real.pi) 0]
      exact (div_le_iff₀ Real.pi_pos).mp hsq |>.trans_eq (mul_comm _ _)
    exact (tendsto_inv_atTop_zero.comp hden).congr fun K ↦ by simp [tSeq, one_div]
  have htSeq_nhds : Filter.Tendsto tSeq Filter.atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within tSeq htSeq_zero
      (Filter.Eventually.of_forall fun K ↦ (htSeq_pos K).ne')
  have hlim : Filter.Tendsto (fun K : ℕ ↦ (1 - f (tSeq K)) / tSeq K) Filter.atTop
      (𝓝 (-deriv f 0)) := by
    have hcomp := (hslope.comp htSeq_nhds).neg
    have hf0 : f 0 = 1 := by
      dsimp [f]; rw [freeGreen_zero zero_lt_one zero_lt_one]; simp
    refine hcomp.congr fun K ↦ ?_
    simp only [Function.comp_def, hf0]; ring
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((|deriv f 0| + 1) * (25 * Real.pi / 32))
  let K : ℕ := max (max 1 M) K₀
  have hK1 : 1 ≤ K := (le_max_left 1 M).trans (le_max_left _ _)
  have hKM : M ≤ K := (le_max_right 1 M).trans (le_max_left _ _)
  have hKK0 : K₀ ≤ K := le_max_right _ _
  have hlb := one_sub_freeGreen_unit_re_ge K hK1
  have hub : (1 - f (tSeq K)) / tSeq K < |deriv f 0| + 1 := by
    have hdist := hM K hKM
    rw [Real.dist_eq, abs_lt] at hdist
    linarith [neg_le_abs (deriv f 0)]
  have hbig : |deriv f 0| + 1 < (32 / (25 * Real.pi)) * (K : ℝ) := by
    have h1 : (|deriv f 0| + 1) * (25 * Real.pi / 32) < (K : ℝ) :=
      hK₀.trans_le (Nat.cast_le.mpr hKK0)
    have hpos : (0 : ℝ) < 32 / (25 * Real.pi) := by positivity
    have hmul := mul_lt_mul_of_pos_left h1 hpos
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hcancel : (32 / (25 * Real.pi)) * ((|deriv f 0| + 1) * (25 * Real.pi / 32)) =
        |deriv f 0| + 1 := by field_simp [hpi]
    linarith
  dsimp [tSeq, f] at hlb hub
  linarith

/-- Non-vacuous `N = 2` free-evolution witness (`L = 1, n = 2, v = 0`): for
`α = ![⟨0, 0⟩, ⟨1, 0⟩]`, `StrictMono α` holds and `theorem_formFactor_evolution` yields a strictly
nonzero determinant both at `t = 0` (value `1`) and at a strictly positive time `t > 0`. -/
theorem twoParticle_freeEvolution_ne_zero :
    ∃ (hα : StrictMono (![(⟨0, 0⟩ : WaveletMode 2), ⟨1, 0⟩] : Fin 2 → WaveletMode 2)),
      let α : {α : Fin 2 → WaveletMode 2 // StrictMono α} := ⟨![⟨0, 0⟩, ⟨1, 0⟩], hα⟩
      ⟪slaterBasis 2 2 α,
        evolutionSlaterOp 1 zero_lt_one (by decide) (v := fun _ _ ↦ 0) continuous_const 0 2
          (slaterBasis 2 2 α)⟫_ℂ = 1 ∧
      ∃ t : ℝ, 0 < t ∧
        (Matrix.of fun i j : Fin 2 ↦
          dressedPsi 1 zero_lt_one (by decide) (v := fun _ _ ↦ 0) continuous_const t
            (α.1 i) (α.1 j)).det ≠ 0 := by
  let α₀ : Fin 2 → WaveletMode 2 := ![⟨0, 0⟩, ⟨1, 0⟩]
  have hα₀ : StrictMono α₀ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [α₀, WaveletMode.lt_iff] at hij ⊢
  let α : {α : Fin 2 → WaveletMode 2 // StrictMono α} := ⟨α₀, hα₀⟩
  refine ⟨hα₀, ?_, ?_⟩
  · rw [evolutionSlaterOp_zero]
    simpa using orthonormal_iff_ite.mp (slaterBasis 2 2).orthonormal α α
  · let D : ℝ → ℂ := fun t ↦ (Matrix.of fun i j : Fin 2 ↦
      dressedPsi 1 zero_lt_one (by decide) (v := fun _ _ ↦ 0) continuous_const t
        (α.1 i) (α.1 j)).det
    have hD0 : D 0 = 1 := by
      dsimp [D]
      rw [← theorem_formFactor_evolution 1 zero_lt_one (by decide) continuous_const 0 α α,
        evolutionSlaterOp_zero]
      simpa using orthonormal_iff_ite.mp (slaterBasis 2 2).orthonormal α α
    have hEntry (i j : Fin 2) : Continuous fun t : ℝ ↦
        dressedPsi 1 zero_lt_one (by decide) (v := fun _ _ ↦ 0) continuous_const t
          (α.1 i) (α.1 j) := by
      have heq : (fun t : ℝ ↦ dressedPsi 1 zero_lt_one (by decide) (v := fun _ _ ↦ 0)
          continuous_const t (α.1 i) (α.1 j)) =
          fun t : ℝ ↦ ⟪waveletBasisVec (α.1 i),
            freeWaveletOp 1 zero_lt_one (by decide) t (waveletBasisVec (α.1 j))⟫_ℂ :=
        funext fun t ↦ by rw [dressedPsi_zero_potential, inner_basis_freeWaveletOp_basis]
      rw [heq]
      exact (innerSL ℂ (waveletBasisVec (α.1 i))).continuous.comp
        (continuous_freeWaveletOp_apply 1 zero_lt_one (by decide) (waveletBasisVec (α.1 j)))
    have hDcont : Continuous D := by
      have hdet2 : D = fun t ↦
          dressedPsi 1 zero_lt_one (by decide) (v := fun _ _ ↦ 0) continuous_const t
            (α.1 0) (α.1 0) *
          dressedPsi 1 zero_lt_one (by decide) (v := fun _ _ ↦ 0) continuous_const t
            (α.1 1) (α.1 1) -
          dressedPsi 1 zero_lt_one (by decide) (v := fun _ _ ↦ 0) continuous_const t
            (α.1 0) (α.1 1) *
          dressedPsi 1 zero_lt_one (by decide) (v := fun _ _ ↦ 0) continuous_const t
            (α.1 1) (α.1 0) := funext fun t ↦ by
        dsimp [D]; rw [Matrix.det_fin_two]; simp
      rw [hdet2]
      exact ((hEntry 0 0).mul (hEntry 1 1)).sub ((hEntry 0 1).mul (hEntry 1 0))
    have hne : ∀ᶠ t in 𝓝 (0 : ℝ), D t ≠ 0 :=
      (hDcont.continuousAt.eventually_ne (by rw [hD0]; exact one_ne_zero))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hne
    refine ⟨δ / 2, half_pos hδ, hball ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    linarith

/-! ### 6. Physical Fock-Space Girardeau Bridge (`BosonWaveletSector`) -/

/-- Physical `N`-boson wavelet subspace of `BosonFockSpace L` spanned by the Girardeau-aligned
wavelet states `fockSignedWaveletState L α`. -/
def BosonWaveletSector (L : ℝ) (n N : ℕ) : Submodule ℂ (BosonFockSpace L) :=
  (Submodule.span ℂ (Set.range fun α : {α : Fin N → WaveletMode n // StrictMono α} ↦
    fockSignedWaveletState L α.1)).topologicalClosure

/-- Closedness of `BosonWaveletSector L n N` in `BosonFockSpace L`. -/
instance instIsClosedBosonWaveletSector (L : ℝ) (n N : ℕ) :
    IsClosed (BosonWaveletSector L n N : Set (BosonFockSpace L)) :=
  Submodule.isClosed_topologicalClosure _

theorem fockSignedWaveletState_mem_bosonWaveletSector (L : ℝ) {n N : ℕ}
    (α : {α : Fin N → WaveletMode n // StrictMono α}) :
    fockSignedWaveletState L α.1 ∈ BosonWaveletSector L n N :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨α, rfl⟩)

/-- Canonical `BosonWaveletSector` basis vector `|ᾱ⟩` (`fockSignedWaveletState L α.1`). -/
def bosonWaveletVec (L : ℝ) (n N : ℕ) (α : {α : Fin N → WaveletMode n // StrictMono α}) :
    BosonWaveletSector L n N :=
  ⟨fockSignedWaveletState L α.1, fockSignedWaveletState_mem_bosonWaveletSector L α⟩

@[simp]
theorem coe_bosonWaveletVec (L : ℝ) (n N : ℕ)
    (α : {α : Fin N → WaveletMode n // StrictMono α}) :
    (bosonWaveletVec L n N α : BosonFockSpace L) = fockSignedWaveletState L α.1 := by rfl

private lemma bosonWaveletVec_span_orth (L : ℝ) (n N : ℕ) :
    (Submodule.span ℂ (Set.range (bosonWaveletVec L n N)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x hx
  have horth (α : {α : Fin N → WaveletMode n // StrictMono α}) :
      ⟪(x : BosonFockSpace L), fockSignedWaveletState L α.1⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp
      ((Submodule.mem_orthogonal _ _).mp hx _ (Submodule.subset_span ⟨α, rfl⟩))
  have hker := Submodule.topologicalClosure_minimal
    (Submodule.span ℂ (Set.range fun α : {α : Fin N → WaveletMode n // StrictMono α} ↦
      fockSignedWaveletState L α.1))
    (t := (innerSL ℂ (x : BosonFockSpace L)).ker)
    (Submodule.span_le.mpr fun _ ⟨α, hα⟩ ↦ by
      rw [← hα, SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        innerSL_apply_apply]; exact horth α)
    (isClosed_singleton.preimage (innerSL ℂ (x : BosonFockSpace L)).continuous :
      IsClosed (((innerSL ℂ (x : BosonFockSpace L)).ker : Submodule ℂ (BosonFockSpace L)) :
        Set (BosonFockSpace L)))
  change (BosonWaveletSector L n N : Submodule ℂ (BosonFockSpace L)) ≤ _ at hker
  exact Subtype.ext (inner_self_eq_zero.mp (hker x.2))

private lemma orthonormal_bosonWaveletVec (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n) (N : ℕ) :
    Orthonormal ℂ (bosonWaveletVec L n N) := by
  classical
  rw [orthonormal_iff_ite]; intro α β
  change ⟪fockSignedWaveletState L α.1, fockSignedWaveletState L β.1⟫_ℂ = if α = β then 1 else 0
  rw [fockSignedWaveletState_def, fockSignedWaveletState_def, inner_smul_left, inner_smul_right,
    inner_fockWaveletState_eq, bosonInner_waveletStateWave hL hn α.2 β.2]
  by_cases hab : α = β
  · subst hab
    have h1 : starRingEnd ℂ ((-1 : ℂ) ^ crossBoxPairCount α.1) *
        ((-1 : ℂ) ^ crossBoxPairCount α.1) = 1 := by
      simp only [map_pow, map_neg, map_one, ← pow_add, ← two_mul, pow_mul]
      norm_num
    simp only [↓reduceIte, mul_comm _ (1 : ℂ), mul_left_comm]
    simpa [mul_assoc] using h1
  · have hcoe : α.1 ≠ β.1 := fun h ↦ hab (Subtype.ext h)
    simp [hab, hcoe]

/-- Complete orthonormal Hilbert basis of `BosonWaveletSector L n N`. -/
def bosonWaveletBasis (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n) (N : ℕ) :
    HilbertBasis {α : Fin N → WaveletMode n // StrictMono α} ℂ (BosonWaveletSector L n N) :=
  have := (instIsClosedBosonWaveletSector L n N).completeSpace_coe
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_bosonWaveletVec L hL hn N)
    (bosonWaveletVec_span_orth L n N)

@[simp]
theorem coe_bosonWaveletBasis (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n) (N : ℕ)
    (α : {α : Fin N → WaveletMode n // StrictMono α}) :
    (bosonWaveletBasis L hL hn N α : BosonFockSpace L) = fockSignedWaveletState L α.1 := by
  rw [bosonWaveletBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]; rfl

/-- Girardeau linear isometry equivalence `SlaterSector n N ≃ₗᵢ[ℂ] BosonWaveletSector L n N`
mapping `slaterBasis n N α` to `bosonWaveletVec L n N α`. -/
def slaterToBosonWaveletEquiv (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n) (N : ℕ) :
    SlaterSector n N ≃ₗᵢ[ℂ] BosonWaveletSector L n N :=
  (slaterBasis n N).repr.trans (bosonWaveletBasis L hL hn N).repr.symm

@[simp]
theorem slaterToBosonWaveletEquiv_basis (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n) (N : ℕ)
    (α : {α : Fin N → WaveletMode n // StrictMono α}) :
    slaterToBosonWaveletEquiv L hL hn N (slaterBasis n N α) = bosonWaveletVec L n N α := by
  rw [slaterToBosonWaveletEquiv, LinearIsometryEquiv.trans_apply,
    HilbertBasis.repr_self, HilbertBasis.repr_symm_single, bosonWaveletBasis,
    HilbertBasis.coe_mkOfOrthogonalEqBot]

@[simp]
theorem slaterToBosonWaveletEquiv_symm_basis (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n) (N : ℕ)
    (α : {α : Fin N → WaveletMode n // StrictMono α}) :
    (slaterToBosonWaveletEquiv L hL hn N).symm (bosonWaveletVec L n N α) = slaterBasis n N α := by
  rw [← slaterToBosonWaveletEquiv_basis L hL hn N α, LinearIsometryEquiv.symm_apply_apply]

/-- Unitary `N`-particle bosonic time evolution `U(t)` on `BosonWaveletSector L n N` induced via
the Girardeau map `slaterToBosonWaveletEquiv`. -/
def bosonWaveletEvolution (L : ℝ) {n : ℕ} (hL : 0 < L) (hn : 0 < n) {v : ℝ → Fin n → ℝ}
    (hv : Continuous v) (t : ℝ) (N : ℕ) :
    BosonWaveletSector L n N ≃ₗᵢ[ℂ] BosonWaveletSector L n N :=
  (slaterToBosonWaveletEquiv L hL hn N).symm.trans
    ((evolutionSlaterOp L hL hn hv t N).trans (slaterToBosonWaveletEquiv L hL hn N))

/-- **Theorem 1 on `BosonWaveletSector`**: the bosonic Fock-space form factor of
`bosonWaveletEvolution` equals `det_{i,j} ψ_t(ᾱ_i, β̄_j)`. -/
theorem theorem_bosonWaveletEvolution_eq_det (L : ℝ) {n N : ℕ} (hL : 0 < L) (hn : 0 < n)
    {v : ℝ → Fin n → ℝ} (hv : Continuous v) (t : ℝ)
    (α β : {α : Fin N → WaveletMode n // StrictMono α}) :
    ⟪bosonWaveletVec L n N α,
        bosonWaveletEvolution L hL hn hv t N (bosonWaveletVec L n N β)⟫_ℂ =
      (Matrix.of fun i j : Fin N ↦ dressedPsi L hL hn hv t (α.1 i) (β.1 j)).det := by
  rw [bosonWaveletEvolution, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    slaterToBosonWaveletEquiv_symm_basis, ← slaterToBosonWaveletEquiv_basis L hL hn N α,
    (slaterToBosonWaveletEquiv L hL hn N).inner_map_map, theorem_formFactor_evolution]

/-- **Free Hamiltonian (`v = 0`) consistency in `BosonFockSpace L`**: evaluating
`bosonWaveletEvolution` against any `N`-particle ring eigenstate `fockEigenstate L m` reproduces
the exact phase `exp(-i t E(λ̄)) ⟪fockEigenstate L m, fockSignedWaveletState L ᾱ⟫`. -/
theorem bosonWaveletEvolution_free_inner_fockEigenstate (L : ℝ) {n N : ℕ} (hL : 0 < L) (hn : 0 < n)
    (t : ℝ) (m : Fin N → ℤ) (α : {α : Fin N → WaveletMode n // StrictMono α}) :
    ⟪fockEigenstate L m,
        ((bosonWaveletEvolution L hL hn (v := fun _ _ ↦ 0) continuous_const t N
          (bosonWaveletVec L n N α) : BosonWaveletSector L n N) : BosonFockSpace L)⟫_ℂ =
      Complex.exp (-Complex.I * (t : ℂ) *
          (eigenstateEnergy (fun j ↦ ringMomentum L (m j)) : ℂ)) *
        ⟪fockEigenstate L m, fockSignedWaveletState L α.1⟫_ℂ := by
  let U := bosonWaveletEvolution L hL hn (v := fun _ _ ↦ 0) continuous_const t N
  have hrep := (bosonWaveletBasis L hL hn N).hasSum_repr (U (bosonWaveletVec L n N α))
  have hsub : HasSum (fun β : {β : Fin N → WaveletMode n // StrictMono β} ↦
      (bosonWaveletBasis L hL hn N).repr (U (bosonWaveletVec L n N α)) β •
        ((bosonWaveletBasis L hL hn N β : BosonWaveletSector L n N) : BosonFockSpace L))
      ((U (bosonWaveletVec L n N α) : BosonWaveletSector L n N) : BosonFockSpace L) :=
    hrep.map ((BosonWaveletSector L n N).subtypeL) ((BosonWaveletSector L n N).subtypeL.continuous)
  have hinn := hsub.map (innerSL ℂ (fockEigenstate L m)) (innerSL ℂ (fockEigenstate L m)).continuous
  have hgoal := hinn.tsum_eq
  simp only [innerSL_apply_apply] at hgoal
  have hts : ⟪fockEigenstate L m,
      ((U (bosonWaveletVec L n N α) : BosonWaveletSector L n N) : BosonFockSpace L)⟫_ℂ =
      ∑' β : {β : Fin N → WaveletMode n // StrictMono β},
        ⟪fockEigenstate L m, fockSignedWaveletState L β.1⟫_ℂ *
          ⟪slaterBasis n N β,
            evolutionSlaterOp L hL hn (v := fun _ _ ↦ 0) continuous_const t N
              (slaterBasis n N α)⟫_ℂ := by
    rw [← hgoal]
    refine tsum_congr fun β ↦ ?_
    simp only [Function.comp_apply, innerSL_apply_apply, map_smul, smul_eq_mul,
      coe_bosonWaveletBasis, HilbertBasis.repr_apply_apply]
    have hc : ⟪bosonWaveletBasis L hL hn N β, U (bosonWaveletVec L n N α)⟫_ℂ =
        ⟪slaterBasis n N β,
          evolutionSlaterOp L hL hn (v := fun _ _ ↦ 0) continuous_const t N
            (slaterBasis n N α)⟫_ℂ := by
      have hU : U (bosonWaveletVec L n N α) = slaterToBosonWaveletEquiv L hL hn N
          (evolutionSlaterOp L hL hn (v := fun _ _ ↦ 0) continuous_const t N (slaterBasis n N α)) :=
        by simp [U, bosonWaveletEvolution]
      have hβ : bosonWaveletBasis L hL hn N β =
          slaterToBosonWaveletEquiv L hL hn N (slaterBasis n N β) := by
        rw [slaterToBosonWaveletEquiv_basis]; ext1; simp
      rw [hU, hβ, (slaterToBosonWaveletEquiv L hL hn N).inner_map_map]
    rw [hc, mul_comm]
  rw [hts]
  exact tsum_fockEigenstate_freeEvolution L hL hn t m α

end Papers.arxiv_2303_17494

end
