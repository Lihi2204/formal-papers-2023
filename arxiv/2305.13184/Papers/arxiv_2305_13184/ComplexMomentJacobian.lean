module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Francesco Mezzadri and Henry Taylor, "A matrix model of a non-Hermitian beta-ensemble",
arXiv:2305.13184 (v2, published in Random Matrices: Th. Appl. 14(1), 2450027, 2025;
DOI: 10.1142/S2010326324500278), https://arxiv.org/abs/2305.13184. Original paper copyright (c)
2023-2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Papers.arxiv_2305_13184.ConfluentDet
public import Papers.arxiv_2305_13184.SpectralBijection

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# Complex Moment Maps and Spectral Jacobian Identities

Complex Fréchet calculus and exact Jacobian determinant formulas for the tridiagonal and spectral
moment maps of the Mezzadri--Taylor non-Hermitian $\beta$-ensemble (`arXiv:2305.13184v2`,
`betaEnsembles_revised.tex`, Section 3).

## Main declarations

- `Papers.«arxiv-2305.13184».abIndexEquiv`, `Papers.«arxiv-2305.13184».packAB`,
  `Papers.«arxiv-2305.13184».volume_preserving_packAB`,
  `Papers.«arxiv-2305.13184».volume_preserving_packAB_symm`,
  `Papers.«arxiv-2305.13184».rLamIndexEquiv`, `Papers.«arxiv-2305.13184».packRLam`,
  `Papers.«arxiv-2305.13184».volume_preserving_packRLam`,
  `Papers.«arxiv-2305.13184».volume_preserving_packRLam_symm`: block coordinate packings for
  `[a_0, ..., a_m, b_0, ..., b_{m-1}]` and `[r'_0, ..., r'_{m-1}, lam_0, ..., lam_m]` as continuous
  `ℂ`-linear equivalences preserving complex Lebesgue volume.
- `Papers.«arxiv-2305.13184».triMomentMapC`,
  `Papers.«arxiv-2305.13184».differentiable_triMomentMapC`,
  `Papers.«arxiv-2305.13184».det_fderiv_triMomentMapC`: tridiagonal complex moment map
  `v ↦ ((T(v)^{k+1})_{0,0})`, global `ℂ`-differentiability, and exact complex Jacobian determinant
  `(-1) ^ (m * (m - 1) / 2) * ∏ j, b_j ^ (2 * j + 1)`.
- `Papers.«arxiv-2305.13184».specMomentMapC`,
  `Papers.«arxiv-2305.13184».triMomentMapC_packAB_eq_specMomentMapC`,
  `Papers.«arxiv-2305.13184».differentiable_specMomentMapC`,
  `Papers.«arxiv-2305.13184».toMatrix_fderiv_specMomentMapC`,
  `Papers.«arxiv-2305.13184».det_fderiv_specMomentMapC`: spectral complex moment map
  `u ↦ (∑ i, r_i * lam_i^{k+1})`, global `ℂ`-differentiability, Forrester confluent matrix
  factorization, and exact complex Jacobian determinant
  `(-1) ^ (m * (m - 1) / 2) * (∏ i, r_i) * Δ(lam)^4`.
- `Papers.«arxiv-2305.13184».det_fderiv_mul_prod_b_eq`,
  `Papers.«arxiv-2305.13184».det_fderiv_eq_vandermonde_pow_four_div`,
  `Papers.«arxiv-2305.13184».det_fderiv_eq_prod_b_div_prod_r`,
  `Papers.«arxiv-2305.13184».det_fderiv_eq_prod_b_div_prod_r_of_canonical`,
  `Papers.«arxiv-2305.13184».det_fderiv_real_eq_norm_sq`,
  `Papers.«arxiv-2305.13184».abs_det_fderiv_real_eq_norm_sq`,
  `Papers.«arxiv-2305.13184».abs_det_fderiv_real_eq_prod_norm_sq_div`,
  `Papers.«arxiv-2305.13184».abs_det_fderiv_real_eq_prod_norm_sq_div_of_canonical`: chain-rule
  complex Jacobian identities and real Cartesian Lebesgue determinant bridges.

## Source correspondence

- `betaEnsembles_revised.tex`:
  - Sec. 3 differential orderings -> `packAB`, `packRLam`,
    `volume_preserving_packAB`, `volume_preserving_packRLam`.
  - Eqs. (3.5) and (3.6) -> `triMomentMapC`,
    `differentiable_triMomentMapC`, `det_fderiv_triMomentMapC`.
  - Eqs. (3.7), (3.8), and (3.9) -> `specMomentMapC`,
    `differentiable_specMomentMapC`, `toMatrix_fderiv_specMomentMapC`, `det_fderiv_specMomentMapC`.
  - Lemma 3.4 / Eq. (3.4) -> `det_fderiv_mul_prod_b_eq`,
    `det_fderiv_eq_vandermonde_pow_four_div`.
  - Theorem 3.1 complex Jacobian and real Cartesian determinant bridge
    -> `det_fderiv_eq_prod_b_div_prod_r`, `det_fderiv_eq_prod_b_div_prod_r_of_canonical`,
    `det_fderiv_real_eq_norm_sq`, `abs_det_fderiv_real_eq_prod_norm_sq_div`.
-/

public section

noncomputable section


namespace Papers.arxiv_2305_13184

open Filter Matrix MeasureTheory Set Topology


/-! ### Coordinate packings and Lebesgue volume preservation -/

private def packCLE {α β γ : Type*} (e : α ⊕ β ≃ γ) :
    ((α → ℂ) × (β → ℂ)) ≃L[ℂ] (γ → ℂ) where
  toFun p k := Sum.elim p.1 p.2 (e.symm k)
  map_add' _ _ := by ext k; simp only [Pi.add_apply]; cases e.symm k <;> rfl
  map_smul' _ _ := by ext k; simp only [Pi.smul_apply, RingHom.id_apply]; cases e.symm k <;> rfl
  invFun v := (fun i ↦ v (e (Sum.inl i)), fun j ↦ v (e (Sum.inr j)))
  left_inv := fun ⟨_, _⟩ ↦ by ext i <;> simp
  right_inv v := by
    ext k; cases h : e.symm k with
    | inl i => simp [e.symm_apply_eq.mp h]
    | inr j => simp [e.symm_apply_eq.mp h]
  continuous_toFun := continuous_pi fun k ↦ by
    cases e.symm k with
    | inl i => simp only [Sum.elim_inl]; exact (continuous_apply i).comp continuous_fst
    | inr j => simp only [Sum.elim_inr]; exact (continuous_apply j).comp continuous_snd
  continuous_invFun := Continuous.prodMk
    (continuous_pi fun i ↦ continuous_apply (e (Sum.inl i)))
    (continuous_pi fun j ↦ continuous_apply (e (Sum.inr j)))

private lemma packCLE_apply {α β γ : Type*} (e : α ⊕ β ≃ γ) (p : (α → ℂ) × (β → ℂ)) (k : γ) :
    packCLE e p k = Sum.elim p.1 p.2 (e.symm k) := rfl

private lemma packCLE_symm_fst {α β γ : Type*} (e : α ⊕ β ≃ γ) (v : γ → ℂ) (i : α) :
    ((packCLE e).symm v).1 i = v (e (Sum.inl i)) := rfl

private lemma packCLE_symm_snd {α β γ : Type*} (e : α ⊕ β ≃ γ) (v : γ → ℂ) (j : β) :
    ((packCLE e).symm v).2 j = v (e (Sum.inr j)) := rfl

private lemma volume_preserving_packCLE {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (e : α ⊕ β ≃ γ) :
    MeasurePreserving (packCLE e) volume volume := by
  let em : ((α → ℂ) × (β → ℂ)) ≃ᵐ (γ → ℂ) := (packCLE e).toHomeomorph.toMeasurableEquiv
  change MeasurePreserving em volume volume
  refine ⟨em.measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
  have hpre : em ⁻¹' (Set.pi Set.univ s) =
      (Set.pi Set.univ fun i : α ↦ s (e (Sum.inl i))) ×ˢ
      (Set.pi Set.univ fun j : β ↦ s (e (Sum.inr j))) := by
    ext ⟨a, b⟩
    simp only [mem_preimage, mem_univ_pi, mem_prod, em, Homeomorph.toMeasurableEquiv_coe,
      ContinuousLinearEquiv.coe_toHomeomorph, packCLE_apply]
    refine ⟨fun h ↦ ⟨fun i ↦ by simpa using h (e (Sum.inl i)),
      fun j ↦ by simpa using h (e (Sum.inr j))⟩, fun ⟨ha, hb⟩ k ↦ ?_⟩
    cases hk : e.symm k with
    | inl i => simpa [e.symm_apply_eq.mp hk] using ha i
    | inr j => simpa [e.symm_apply_eq.mp hk] using hb j
  rw [em.map_apply, hpre, Measure.volume_eq_prod, Measure.prod_prod,
    MeasureTheory.volume_pi_pi, MeasureTheory.volume_pi_pi,
    ← Fintype.prod_sum_type (fun x : α ⊕ β ↦ (volume : Measure ℂ) (s (e x))),
    e.prod_comp (fun k ↦ (volume : Measure ℂ) (s k))]

/-- Block index equivalence `Fin (m + 1) ⊕ Fin m ≃ Fin (2 * m + 1)` placing `a_0, ..., a_m` in
positions `0 .. m` and `b_0, ..., b_{m-1}` in positions `m + 1 .. 2 * m`. -/
def abIndexEquiv (m : ℕ) : Fin (m + 1) ⊕ Fin m ≃ Fin (2 * m + 1) :=
  finSumFinEquiv.trans (finCongr (by omega : (m + 1) + m = 2 * m + 1))

@[simp] theorem abIndexEquiv_inl (m : ℕ) (i : Fin (m + 1)) :
    abIndexEquiv m (Sum.inl i) = ⟨i.1, by omega⟩ := by ext; simp [abIndexEquiv]

@[simp] theorem abIndexEquiv_inr (m : ℕ) (j : Fin m) :
    abIndexEquiv m (Sum.inr j) = ⟨m + 1 + j.1, by omega⟩ := by ext; simp [abIndexEquiv]

/-- Continuous `ℂ`-linear equivalence packing tridiagonal parameters `(a, b)` into
`Fin (2 * m + 1) → ℂ` in block order `[a_0, ..., a_m, b_0, ..., b_{m-1}]`. -/
def packAB (m : ℕ) : ((Fin (m + 1) → ℂ) × (Fin m → ℂ)) ≃L[ℂ] (Fin (2 * m + 1) → ℂ) :=
  packCLE (abIndexEquiv m)

theorem packAB_apply (m : ℕ) (p : (Fin (m + 1) → ℂ) × (Fin m → ℂ)) (k : Fin (2 * m + 1)) :
    packAB m p k =
      if h : k.1 < m + 1 then p.1 ⟨k.1, h⟩ else p.2 ⟨k.1 - (m + 1), by omega⟩ := by
  rw [packAB, packCLE_apply]
  by_cases h : k.1 < m + 1
  · simp [(abIndexEquiv m).symm_apply_eq.mpr
      (Fin.ext (by simp) : k = abIndexEquiv m (Sum.inl ⟨k.1, h⟩)), h]
  · simp [(abIndexEquiv m).symm_apply_eq.mpr
      (Fin.ext (by simp; omega) : k = abIndexEquiv m (Sum.inr ⟨k.1 - (m + 1), by omega⟩)), h]

@[simp] theorem packAB_symm_fst (m : ℕ) (v : Fin (2 * m + 1) → ℂ) (i : Fin (m + 1)) :
    ((packAB m).symm v).1 i = v ⟨i.1, by omega⟩ := by
  rw [packAB, packCLE_symm_fst, abIndexEquiv_inl]

@[simp] theorem packAB_symm_snd (m : ℕ) (v : Fin (2 * m + 1) → ℂ) (j : Fin m) :
    ((packAB m).symm v).2 j = v ⟨m + 1 + j.1, by omega⟩ := by
  rw [packAB, packCLE_symm_snd, abIndexEquiv_inr]

/-- `packAB m` preserves Lebesgue volume on `((Fin (m + 1) → ℂ) × (Fin m → ℂ))`. -/
theorem volume_preserving_packAB (m : ℕ) : MeasurePreserving (packAB m) volume volume :=
  volume_preserving_packCLE (abIndexEquiv m)

/-- `(packAB m).symm` preserves Lebesgue volume on `Fin (2 * m + 1) → ℂ`. -/
theorem volume_preserving_packAB_symm (m : ℕ) :
    MeasurePreserving (packAB m).symm volume volume :=
  MeasurePreserving.symm (packAB m).toHomeomorph.toMeasurableEquiv (volume_preserving_packAB m)

/-- Block index equivalence `Fin m ⊕ Fin (m + 1) ≃ Fin (2 * m + 1)` placing `r'_0, ..., r'_{m-1}`
in positions `0 .. m - 1` and `lam_0, ..., lam_m` in positions `m .. 2 * m`. -/
def rLamIndexEquiv (m : ℕ) : Fin m ⊕ Fin (m + 1) ≃ Fin (2 * m + 1) :=
  finSumFinEquiv.trans (finCongr (by omega : m + (m + 1) = 2 * m + 1))

@[simp] theorem rLamIndexEquiv_inl (m : ℕ) (j : Fin m) :
    rLamIndexEquiv m (Sum.inl j) = ⟨j.1, by omega⟩ := by ext; simp [rLamIndexEquiv]

@[simp] theorem rLamIndexEquiv_inr (m : ℕ) (i : Fin (m + 1)) :
    rLamIndexEquiv m (Sum.inr i) = ⟨m + i.1, by omega⟩ := by ext; simp [rLamIndexEquiv]

/-- Continuous `ℂ`-linear equivalence packing spectral parameters `(r', lam)` into
`Fin (2 * m + 1) → ℂ` in block order `[r'_0, ..., r'_{m-1}, lam_0, ..., lam_m]`. -/
def packRLam (m : ℕ) : ((Fin m → ℂ) × (Fin (m + 1) → ℂ)) ≃L[ℂ] (Fin (2 * m + 1) → ℂ) :=
  packCLE (rLamIndexEquiv m)

theorem packRLam_apply (m : ℕ) (p : (Fin m → ℂ) × (Fin (m + 1) → ℂ)) (k : Fin (2 * m + 1)) :
    packRLam m p k =
      if h : k.1 < m then p.1 ⟨k.1, h⟩ else p.2 ⟨k.1 - m, by omega⟩ := by
  rw [packRLam, packCLE_apply]
  by_cases h : k.1 < m
  · simp [(rLamIndexEquiv m).symm_apply_eq.mpr
      (Fin.ext (by simp) : k = rLamIndexEquiv m (Sum.inl ⟨k.1, h⟩)), h]
  · simp [(rLamIndexEquiv m).symm_apply_eq.mpr
      (Fin.ext (by simp; omega) : k = rLamIndexEquiv m (Sum.inr ⟨k.1 - m, by omega⟩)), h]

@[simp] theorem packRLam_symm_fst (m : ℕ) (u : Fin (2 * m + 1) → ℂ) (j : Fin m) :
    ((packRLam m).symm u).1 j = u ⟨j.1, by omega⟩ := by
  rw [packRLam, packCLE_symm_fst, rLamIndexEquiv_inl]

@[simp] theorem packRLam_symm_snd (m : ℕ) (u : Fin (2 * m + 1) → ℂ) (i : Fin (m + 1)) :
    ((packRLam m).symm u).2 i = u ⟨m + i.1, by omega⟩ := by
  rw [packRLam, packCLE_symm_snd, rLamIndexEquiv_inr]

/-- `packRLam m` preserves Lebesgue volume on `((Fin m → ℂ) × (Fin (m + 1) → ℂ))`. -/
theorem volume_preserving_packRLam (m : ℕ) : MeasurePreserving (packRLam m) volume volume :=
  volume_preserving_packCLE (rLamIndexEquiv m)

/-- `(packRLam m).symm` preserves Lebesgue volume on `Fin (2 * m + 1) → ℂ`. -/
theorem volume_preserving_packRLam_symm (m : ℕ) :
    MeasurePreserving (packRLam m).symm volume volume :=
  MeasurePreserving.symm (packRLam m).toHomeomorph.toMeasurableEquiv (volume_preserving_packRLam m)

/-! ### Complex coordinate Fréchet matrix helper -/

private lemma toMatrix_fderiv_pi_apply_complex {N : ℕ} {f : (Fin N → ℂ) → (Fin N → ℂ)}
    {v : Fin N → ℂ} (hf : DifferentiableAt ℂ f v) (p q : Fin N) :
    LinearMap.toMatrix (Pi.basisFun ℂ (Fin N)) (Pi.basisFun ℂ (Fin N))
        (fderiv ℂ f v).toLinearMap p q =
      deriv (fun t : ℂ ↦ f (Function.update v q t) p) (v q) := by
  have hmat : LinearMap.toMatrix (Pi.basisFun ℂ (Fin N)) (Pi.basisFun ℂ (Fin N))
      (fderiv ℂ f v).toLinearMap p q = (fderiv ℂ f v) (Pi.single q 1) p := by simp
  rw [hmat]
  let e_q : Fin N → ℂ := Pi.single q 1
  let γ : ℂ → (Fin N → ℂ) := fun t ↦ v + (t - v q) • e_q
  have hγ_eq : ∀ t, γ t = Function.update v q t := fun t ↦ by
    ext k; by_cases hkq : k = q <;> simp [γ, e_q, hkq]
  have hγ_val : γ (v q) = v := by simp [γ]
  have hγ_deriv : HasDerivAt γ e_q (v q) := by
    simpa [γ] using (((hasDerivAt_id (v q)).sub_const (v q)).smul_const e_q).const_add v
  have hf' : HasFDerivAt f (fderiv ℂ f v) (γ (v q)) := hγ_val.symm ▸ hf.hasFDerivAt
  have hproj : HasDerivAt (fun t ↦ f (Function.update v q t) p)
      ((fderiv ℂ f v) e_q p) (v q) := by
    have h2 := ((ContinuousLinearMap.proj p : (Fin N → ℂ) →L[ℂ] ℂ).hasFDerivAt).comp_hasDerivAt
      (v q) (hf'.comp_hasDerivAt (v q) hγ_deriv)
    simpa only [Function.comp_def, ContinuousLinearMap.proj_apply, hγ_eq] using h2
  exact hproj.deriv.symm

/-! ### Tridiagonal complex moment map and exact Jacobian determinant -/

/-- The tridiagonal complex moment map `v ↦ ((T(v)^{k+1})_{0,0})` on packed coordinates
`v = packAB m (a, b)`. -/
def triMomentMapC (m : ℕ) (v : Fin (2 * m + 1) → ℂ) : Fin (2 * m + 1) → ℂ :=
  fun k ↦ (tridiagMat ((packAB m).symm v).1 ((packAB m).symm v).2 ^ (k.1 + 1)) 0 0

theorem triMomentMapC_apply (m : ℕ) (v : Fin (2 * m + 1) → ℂ) (k : Fin (2 * m + 1)) :
    triMomentMapC m v k =
      (tridiagMat ((packAB m).symm v).1 ((packAB m).symm v).2 ^ (k.1 + 1)) 0 0 := by rfl

private def triPowRowC (m : ℕ) (v : Fin (2 * m + 1) → ℂ) (k : ℕ) (i : Fin (m + 1)) : ℂ :=
  (tridiagMat ((packAB m).symm v).1 ((packAB m).symm v).2 ^ k) 0 i

private lemma triPowRowC_zero (m : ℕ) (v : Fin (2 * m + 1) → ℂ) (i : Fin (m + 1)) :
    triPowRowC m v 0 i = if i = 0 then 1 else 0 := by
  simp [triPowRowC, Matrix.one_apply, eq_comm]

private lemma triPowRowC_succ (m : ℕ) (v : Fin (2 * m + 1) → ℂ) (k : ℕ) (i : Fin (m + 1)) :
    triPowRowC m v (k + 1) i =
      (if hi : 0 < i.1 then triPowRowC m v k ⟨i.1 - 1, by omega⟩ else 0) +
      triPowRowC m v k i * v (interleaveToBlockEquiv m ⟨2 * i.1, by omega⟩) +
      (if hi : i.1 < m then
          triPowRowC m v k ⟨i.1 + 1, by omega⟩ *
            v (interleaveToBlockEquiv m ⟨2 * i.1 + 1, by omega⟩) else 0) := by
  unfold triPowRowC
  rw [pow_succ, mul_tridiagMat_col_eq]
  congr 1
  · congr 1; rw [packAB_symm_fst, interleaveToBlockEquiv_even]
  · split_ifs with hi
    · congr 1; rw [packAB_symm_snd, interleaveToBlockEquiv_odd m ⟨i.1, hi⟩]
      congr 1; ext; dsimp; omega
    · rfl

private lemma triPowRowC_eq_zero_of_lt (m : ℕ) (v : Fin (2 * m + 1) → ℂ) :
    ∀ k (i : Fin (m + 1)), k < i.1 → triPowRowC m v k i = 0 := by
  intro k; induction k with
  | zero => intro i hi; rw [triPowRowC_zero, ite_eq_right_iff]; intro h; subst h; simp at hi
  | succ k ih =>
    intro i hi; rw [triPowRowC_succ]
    have h1 : (if h0 : 0 < i.1 then triPowRowC m v k ⟨i.1 - 1, by omega⟩ else 0) = 0 := by
      split_ifs with h0
      · exact ih ⟨i.1 - 1, by omega⟩ (by dsimp; omega)
      · rfl
    have h3 : (if hm : i.1 < m then triPowRowC m v k ⟨i.1 + 1, by omega⟩ *
        v (interleaveToBlockEquiv m ⟨2 * i.1 + 1, by omega⟩) else 0) = 0 := by
      split_ifs with hm
      · rw [ih ⟨i.1 + 1, by omega⟩ (by dsimp; omega), zero_mul]
      · rfl
    rw [h1, ih i (by omega), h3]; ring

private lemma triPowRowC_diag (m : ℕ) (v : Fin (2 * m + 1) → ℂ) :
    ∀ r (hr : r < m + 1), triPowRowC m v r ⟨r, hr⟩ = 1 := by
  intro r; induction r with
  | zero => intro _; simp [triPowRowC_zero]
  | succ r ih =>
    intro hr; rw [triPowRowC_succ]
    have h0 : 0 < (⟨r + 1, hr⟩ : Fin (m + 1)).1 := Nat.succ_pos r
    have hr1 : (⟨(⟨r + 1, hr⟩ : Fin (m + 1)).1 - 1, by omega⟩ : Fin (m + 1)) =
        ⟨r, by omega⟩ := Fin.ext (by simp)
    rw [dite_eq_left h0, hr1, ih (by omega),
      triPowRowC_eq_zero_of_lt m v r ⟨r + 1, hr⟩ (by dsimp; omega), zero_mul, add_zero]
    split_ifs with hm
    · rw [triPowRowC_eq_zero_of_lt m v r _ (by dsimp; omega), zero_mul, add_zero]
    · rw [add_zero]

private lemma triPowRowC_congr_lt (m : ℕ) {v v' : Fin (2 * m + 1) → ℂ} :
    ∀ k (i : Fin (m + 1)),
      (∀ idx : Fin (2 * m + 1), idx.1 < k + i.1 →
        v (interleaveToBlockEquiv m idx) = v' (interleaveToBlockEquiv m idx)) →
      triPowRowC m v k i = triPowRowC m v' k i := by
  intro k; induction k with
  | zero => intro i _; rw [triPowRowC_zero, triPowRowC_zero]
  | succ k ih =>
    intro i hagree; rw [triPowRowC_succ, triPowRowC_succ]
    have h1 : (if h0 : 0 < i.1 then triPowRowC m v k ⟨i.1 - 1, by omega⟩ else 0) =
        (if h0 : 0 < i.1 then triPowRowC m v' k ⟨i.1 - 1, by omega⟩ else 0) := by
      split_ifs with h0
      · exact ih ⟨i.1 - 1, by omega⟩ fun idx hidx ↦ hagree idx (by dsimp at hidx; omega)
      · rfl
    have h2 : triPowRowC m v k i * v (interleaveToBlockEquiv m ⟨2 * i.1, by omega⟩) =
        triPowRowC m v' k i * v' (interleaveToBlockEquiv m ⟨2 * i.1, by omega⟩) := by
      by_cases hlt : k < i.1
      · rw [triPowRowC_eq_zero_of_lt m v k i hlt, triPowRowC_eq_zero_of_lt m v' k i hlt,
          zero_mul, zero_mul]
      · rw [ih i (fun idx hidx ↦ hagree idx (by omega)),
          hagree ⟨2 * i.1, by omega⟩ (by dsimp; omega)]
    have h3 : (if hm : i.1 < m then triPowRowC m v k ⟨i.1 + 1, by omega⟩ *
          v (interleaveToBlockEquiv m ⟨2 * i.1 + 1, by omega⟩) else 0) =
        (if hm : i.1 < m then triPowRowC m v' k ⟨i.1 + 1, by omega⟩ *
          v' (interleaveToBlockEquiv m ⟨2 * i.1 + 1, by omega⟩) else 0) := by
      split_ifs with hm
      · by_cases hlt : k < i.1 + 1
        · rw [triPowRowC_eq_zero_of_lt m v k _ hlt, triPowRowC_eq_zero_of_lt m v' k _ hlt,
            zero_mul, zero_mul]
        · rw [ih ⟨i.1 + 1, by omega⟩ (fun idx hidx ↦ hagree idx (by dsimp at hidx; omega)),
            hagree ⟨2 * i.1 + 1, by omega⟩ (by dsimp; omega)]
      · rfl
    rw [h1, h2, h3]

private def subdiagIco {m : ℕ} (b : Fin m → ℂ) (i s : ℕ) : ℂ :=
  ∏ l ∈ Finset.univ.filter (fun l : Fin m ↦ i ≤ m - 1 - l.1 ∧ m - 1 - l.1 < s), b l

private lemma subdiagIco_self {m : ℕ} (b : Fin m → ℂ) (s : ℕ) : subdiagIco b s s = 1 := by
  unfold subdiagIco
  have h : Finset.univ.filter (fun l : Fin m ↦ s ≤ m - 1 - l.1 ∧ m - 1 - l.1 < s) = ∅ := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    omega
  simp [h]

private lemma subdiagIco_step {m : ℕ} (b : Fin m → ℂ) {i s : ℕ} (his : i < s) (him : i < m) :
    subdiagIco b (i + 1) s * b ⟨m - 1 - i, by omega⟩ = subdiagIco b i s := by
  unfold subdiagIco
  have hset : Finset.univ.filter (fun l : Fin m ↦ i ≤ m - 1 - l.1 ∧ m - 1 - l.1 < s) =
      insert ⟨m - 1 - i, by omega⟩
        (Finset.univ.filter (fun l : Fin m ↦ i + 1 ≤ m - 1 - l.1 ∧ m - 1 - l.1 < s)) := by
    ext l; have hl : l.1 < m := l.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
  have hnot : (⟨m - 1 - i, by omega⟩ : Fin m) ∉
      Finset.univ.filter (fun l : Fin m ↦ i + 1 ≤ m - 1 - l.1 ∧ m - 1 - l.1 < s) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [hset, Finset.prod_insert hnot, mul_comm]

private lemma triPowRowC_update_sub (m : ℕ) (v : Fin (2 * m + 1) → ℂ)
    (r : Fin (2 * m + 1)) (t : ℂ) :
    ∀ d (i : Fin (m + 1)), i.1 + d = r.1 / 2 →
      triPowRowC m (Function.update v (interleaveToBlockEquiv m r) t) (r.1 + 1 - i.1) i -
      triPowRowC m (Function.update v (interleaveToBlockEquiv m r) 0) (r.1 + 1 - i.1) i =
        subdiagIco ((packAB m).symm v).2 i.1 (r.1 / 2) * t := by
  intro d
  let q := interleaveToBlockEquiv m r
  have hagree : ∀ idx : Fin (2 * m + 1), idx.1 < r.1 →
      Function.update v q t (interleaveToBlockEquiv m idx) =
        Function.update v q 0 (interleaveToBlockEquiv m idx) := fun idx hidx ↦ by
    have hne : interleaveToBlockEquiv m idx ≠ q := fun h ↦ by
      have := congrArg Fin.val ((interleaveToBlockEquiv m).injective h); omega
    simp [Function.update_of_ne hne]
  have ht1_eq (k : ℕ) (j : Fin (m + 1)) (hk : k + j.1 < r.1) :
      triPowRowC m (Function.update v q t) k j =
        triPowRowC m (Function.update v q 0) k j :=
    triPowRowC_congr_lt m k j fun idx h ↦ hagree idx (by omega)
  have ht2_gen (k : ℕ) (i : Fin (m + 1)) (hk : k + i.1 ≤ r.1) (hi2 : 2 * i.1 < r.1) :
      triPowRowC m (Function.update v q t) k i *
        Function.update v q t (interleaveToBlockEquiv m ⟨2 * i.1, by omega⟩) =
      triPowRowC m (Function.update v q 0) k i *
        Function.update v q 0 (interleaveToBlockEquiv m ⟨2 * i.1, by omega⟩) := by
    rw [triPowRowC_congr_lt m k i (fun idx h ↦ hagree idx (by omega)),
      hagree ⟨2 * i.1, by omega⟩ (by dsimp; omega)]
  induction d with
  | zero =>
    intro i hi
    have hico : subdiagIco ((packAB m).symm v).2 i.1 (r.1 / 2) = 1 := by
      rw [show i.1 = r.1 / 2 by omega, subdiagIco_self]
    by_cases heven : r.1 % 2 = 0
    · have hri : r.1 = 2 * i.1 := by omega
      rw [show r.1 + 1 - i.1 = i.1 + 1 by omega, triPowRowC_succ m _ i.1 i,
        triPowRowC_succ m _ i.1 i]
      have ht3 (x : ℂ) : (if hm : i.1 < m then
            triPowRowC m (Function.update v q x) i.1 ⟨i.1 + 1, by omega⟩ *
              Function.update v q x (interleaveToBlockEquiv m ⟨2 * i.1 + 1, by omega⟩) else 0) =
          0 := by
        split_ifs with hm
        · rw [triPowRowC_eq_zero_of_lt m _ i.1 ⟨i.1 + 1, by omega⟩ (by dsimp; omega), zero_mul]
        · rfl
      have hq_eq : interleaveToBlockEquiv m ⟨2 * i.1, by omega⟩ = q :=
        congrArg (interleaveToBlockEquiv m) (Fin.ext hri.symm)
      change (_ + _ + _) - (_ + _ + _) = _
      rw [ht3 t, ht3 0, hq_eq, triPowRowC_diag m _ i.1 i.2, triPowRowC_diag m _ i.1 i.2, hico]
      dsimp only [q] at ht1_eq ⊢
      rw [Function.update_self, Function.update_self]
      by_cases h0 : 0 < i.1
      · simp only [h0, ↓reduceDIte]; rw [ht1_eq i.1 _ (by dsimp; omega)]; ring
      · simp only [h0, ↓reduceDIte]; ring
    · have hri : r.1 = 2 * i.1 + 1 := by omega
      have him : i.1 < m := by omega
      rw [show r.1 + 1 - i.1 = (i.1 + 1) + 1 by omega, triPowRowC_succ m _ (i.1 + 1) i,
        triPowRowC_succ m _ (i.1 + 1) i]
      have hq_eq : interleaveToBlockEquiv m ⟨2 * i.1 + 1, by omega⟩ = q :=
        congrArg (interleaveToBlockEquiv m) (Fin.ext hri.symm)
      change (_ + _ + _) - (_ + _ + _) = _
      rw [ht2_gen (i.1 + 1) i (by omega) (by omega), dite_eq_left him, dite_eq_left him, hq_eq,
        triPowRowC_diag m _ (i.1 + 1) (by omega), triPowRowC_diag m _ (i.1 + 1) (by omega), hico]
      dsimp only [q] at ht1_eq ⊢
      rw [Function.update_self, Function.update_self]
      by_cases h0 : 0 < i.1
      · simp only [h0, ↓reduceDIte]; rw [ht1_eq (i.1 + 1) _ (by dsimp; omega)]; ring
      · simp only [h0, ↓reduceDIte]; ring
  | succ d ih =>
    intro i hi
    have his : i.1 < r.1 / 2 := by omega
    have him : i.1 < m := by omega
    rw [show r.1 + 1 - i.1 = (r.1 - i.1) + 1 by omega, triPowRowC_succ m _ (r.1 - i.1) i,
      triPowRowC_succ m _ (r.1 - i.1) i]
    have hne_b : interleaveToBlockEquiv m ⟨2 * i.1 + 1, by omega⟩ ≠ q := fun h ↦ by
      have := congrArg Fin.val ((interleaveToBlockEquiv m).injective h); dsimp at this; omega
    have hb_val : v (interleaveToBlockEquiv m ⟨2 * i.1 + 1, by omega⟩) =
        ((packAB m).symm v).2 ⟨m - 1 - i.1, by omega⟩ := by
      rw [packAB_symm_snd, interleaveToBlockEquiv_odd m ⟨i.1, him⟩]; congr 1; ext; dsimp; omega
    change (_ + _ + _) - (_ + _ + _) = _
    rw [ht2_gen (r.1 - i.1) i (by omega) (by omega), dite_eq_left him, dite_eq_left him,
      Function.update_of_ne hne_b, Function.update_of_ne hne_b, hb_val]
    have hstep := ih ⟨i.1 + 1, by omega⟩ (by dsimp; omega)
    rw [show r.1 + 1 - (i.1 + 1) = r.1 - i.1 by omega] at hstep
    dsimp only [q] at ht1_eq hstep ⊢
    by_cases h0 : 0 < i.1
    · simp only [h0, ↓reduceDIte]
      rw [ht1_eq (r.1 - i.1) _ (by dsimp; omega)]
      linear_combination
        hstep * ((packAB m).symm v).2 ⟨m - 1 - i.1, by omega⟩ +
          (subdiagIco_step ((packAB m).symm v).2 his him) * t
    · simp only [h0, ↓reduceDIte]
      linear_combination
        hstep * ((packAB m).symm v).2 ⟨m - 1 - i.1, by omega⟩ +
          (subdiagIco_step ((packAB m).symm v).2 his him) * t

private lemma triMomentMapC_update (m : ℕ) (v : Fin (2 * m + 1) → ℂ)
    (r : Fin (2 * m + 1)) (t : ℂ) :
    triMomentMapC m (Function.update v (interleaveToBlockEquiv m r) t) r =
      triMomentMapC m (Function.update v (interleaveToBlockEquiv m r) 0) r +
        subdiagIco ((packAB m).symm v).2 0 (r.1 / 2) * t := by
  have h := triPowRowC_update_sub m v r t (r.1 / 2) 0 (by simp)
  simp only [Fin.val_zero, Nat.sub_zero] at h
  change triPowRowC m _ (r.1 + 1) 0 = triPowRowC m _ (r.1 + 1) 0 + _
  linear_combination h

/-- `triMomentMapC m` is globally `ℂ`-differentiable on `Fin (2 * m + 1) → ℂ`. -/
theorem differentiable_triMomentMapC (m : ℕ) : Differentiable ℂ (triMomentMapC m) := by
  have hrow : ∀ k (i : Fin (m + 1)), Differentiable ℂ (fun v ↦ triPowRowC m v k i) := by
    intro k; induction k with
    | zero => intro i; simp_rw [triPowRowC_zero]; exact differentiable_const _
    | succ k ih =>
      intro i; simp_rw [triPowRowC_succ]
      refine Differentiable.add (Differentiable.add ?_ ((ih i).mul (differentiable_apply _))) ?_
      · split_ifs with h0
        · exact ih _
        · exact differentiable_const 0
      · split_ifs with hm
        · exact (ih _).mul (differentiable_apply _)
        · exact differentiable_const 0
  exact differentiable_pi.mpr fun k ↦ hrow (k.1 + 1) 0

private def parityEquiv (m : ℕ) : Fin (m + 1) ⊕ Fin m ≃ Fin (2 * m + 1) where
  toFun
    | Sum.inl i => ⟨2 * i.1, by omega⟩
    | Sum.inr j => ⟨2 * j.1 + 1, by omega⟩
  invFun k :=
    if h : k.1 % 2 = 0 then Sum.inl ⟨k.1 / 2, by omega⟩ else Sum.inr ⟨k.1 / 2, by omega⟩
  left_inv x := by
    cases x with
    | inl i => simp [Nat.mul_mod_right]
    | inr j => simp [show (2 * j.1 + 1) % 2 = 1 by omega, show (2 * j.1 + 1) / 2 = j.1 by omega]
  right_inv k := by
    by_cases h : k.1 % 2 = 0 <;> simp only [h, ↓reduceDIte] <;> ext <;> dsimp <;> omega

private lemma prod_subdiagIco {m n : ℕ} (hn : m ≤ n) (b : Fin m → ℂ) :
    (∏ s : Fin n, subdiagIco b 0 s.1) = ∏ j : Fin m, b j ^ (n - m + j.val) := by
  simp_rw [subdiagIco, zero_le, true_and, Finset.prod_filter]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← Finset.prod_filter, Finset.prod_const]
  congr 1
  have hfilt : Finset.univ.filter (fun s : Fin n ↦ m - 1 - j.1 < s.1) =
      Finset.Ioi (⟨m - 1 - j.1, by omega⟩ : Fin n) := by ext s; simp [Fin.lt_def]
  rw [hfilt, Fin.card_Ioi]
  have hj : j.1 < m := j.2
  dsimp; omega

/-- Exact complex Jacobian determinant of `triMomentMapC m` on `Fin (2 * m + 1) → ℂ`:
`(fderiv ℂ (triMomentMapC m) v).det = (-1) ^ (m * (m - 1) / 2) * ∏ j, b_j ^ (2 * j + 1)`. -/
theorem det_fderiv_triMomentMapC (m : ℕ) (v : Fin (2 * m + 1) → ℂ) :
    (fderiv ℂ (triMomentMapC m) v).det =
      (-1 : ℂ) ^ (m * (m - 1) / 2) *
        ∏ j : Fin m, (((packAB m).symm v).2 j) ^ (2 * j.val + 1) := by
  let b := ((packAB m).symm v).2
  let σ : Equiv.Perm (Fin (2 * m + 1)) := interleaveToBlockEquiv m
  let J := LinearMap.toMatrix (Pi.basisFun ℂ (Fin (2 * m + 1)))
    (Pi.basisFun ℂ (Fin (2 * m + 1))) (fderiv ℂ (triMomentMapC m) v).toLinearMap
  have hJ_apply (p q : Fin (2 * m + 1)) :
      J p q = deriv (fun t : ℂ ↦ triMomentMapC m (Function.update v q t) p) (v q) :=
    toMatrix_fderiv_pi_apply_complex (differentiable_triMomentMapC m v) p q
  let M := J.submatrix id σ
  have hlower : M.IsLowerTriangular := by
    intro p q hpq
    simp only [M, submatrix_apply, id_eq, hJ_apply]
    have hconst : (fun t : ℂ ↦ triMomentMapC m (Function.update v (σ q) t) p) =
        fun _ ↦ triMomentMapC m v p := funext fun t ↦
      triPowRowC_congr_lt m (p.1 + 1) 0 fun idx hidx ↦ Function.update_of_ne
        (fun h ↦ by
          have hi := σ.injective h; subst hi
          have hlt : p.1 < idx.1 := hpq; dsimp at hidx; omega) t v
    rw [hconst, deriv_const]
  have hdiag (r : Fin (2 * m + 1)) : M r r = subdiagIco b 0 (r.1 / 2) := by
    simp only [M, submatrix_apply, id_eq, hJ_apply]
    have hf : (fun t : ℂ ↦ triMomentMapC m (Function.update v (σ r) t) r) =
        fun t ↦ triMomentMapC m (Function.update v (σ r) 0) r + subdiagIco b 0 (r.1 / 2) * t :=
      funext fun t ↦ triMomentMapC_update m v r t
    rw [hf]
    have hd : HasDerivAt
        (fun t : ℂ ↦ triMomentMapC m (Function.update v (σ r) 0) r + subdiagIco b 0 (r.1 / 2) * t)
        (subdiagIco b 0 (r.1 / 2)) (v (σ r)) := by
      simpa using ((hasDerivAt_id (v (σ r))).const_mul (subdiagIco b 0 (r.1 / 2))).const_add
        (triMomentMapC m (Function.update v (σ r) 0) r)
    exact hd.deriv
  have hMdet_perm : M.det = (-1 : ℂ) ^ (m * (m - 1) / 2) * J.det := by
    dsimp only [M]; rw [Matrix.det_permute', sign_interleaveToBlockEquiv]; push_cast; rfl
  have hJdet : J.det = (-1 : ℂ) ^ (m * (m - 1) / 2) * M.det := by
    rw [hMdet_perm, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Pi.basisFun ℂ (Fin (2 * m + 1)))]
  change J.det = _
  rw [hJdet, Matrix.det_of_isLowerTriangular M hlower]
  congr 1
  rw [← (parityEquiv m).prod_comp (fun k ↦ M k k), Fintype.prod_sum_type]
  have hev : (∏ s : Fin (m + 1), M (parityEquiv m (Sum.inl s)) (parityEquiv m (Sum.inl s))) =
      ∏ j : Fin m, b j ^ (j.val + 1) := by
    have h1 : ∀ s : Fin (m + 1),
        M (parityEquiv m (Sum.inl s)) (parityEquiv m (Sum.inl s)) = subdiagIco b 0 s.1 :=
      fun s ↦ by rw [hdiag]; congr 1; dsimp [parityEquiv]; omega
    simp_rw [h1]
    simpa [Nat.add_sub_cancel_left, add_comm] using prod_subdiagIco (Nat.le_succ m) b
  have hod : (∏ s : Fin m, M (parityEquiv m (Sum.inr s)) (parityEquiv m (Sum.inr s))) =
      ∏ j : Fin m, b j ^ j.val := by
    have h1 : ∀ s : Fin m,
        M (parityEquiv m (Sum.inr s)) (parityEquiv m (Sum.inr s)) = subdiagIco b 0 s.1 :=
      fun s ↦ by rw [hdiag]; congr 1; dsimp [parityEquiv]; omega
    simp_rw [h1]
    simpa using prod_subdiagIco (le_refl m) b
  rw [hev, hod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← pow_add]; congr 1; omega

/-! ### Spectral complex moment map and Forrester confluent Jacobian -/

/-- The spectral complex moment map `u ↦ (∑ i, fullWeightsC r' i * lam i ^ (k + 1))` on packed
coordinates `u = packRLam m (r', lam)`. -/
def specMomentMapC (m : ℕ) (u : Fin (2 * m + 1) → ℂ) : Fin (2 * m + 1) → ℂ :=
  fun k ↦ ∑ i : Fin (m + 1),
    fullWeightsC ((packRLam m).symm u).1 i * ((packRLam m).symm u).2 i ^ (k.1 + 1)

theorem specMomentMapC_apply (m : ℕ) (u : Fin (2 * m + 1) → ℂ) (k : Fin (2 * m + 1)) :
    specMomentMapC m u k =
      ∑ i : Fin (m + 1),
        fullWeightsC ((packRLam m).symm u).1 i * ((packRLam m).symm u).2 i ^ (k.1 + 1) := by rfl

/-- For any canonical eigenbasis diagonalization `tridiagMat a b = R * Matrix.diagonal lam * R⁻¹`,
`triMomentMapC m` on `packAB m (a, b)` agrees with `specMomentMapC m` on
`packRLam m (fun j ↦ R 0 j.castSucc, lam)`. -/
theorem triMomentMapC_packAB_eq_specMomentMapC {m : ℕ} {a : Fin (m + 1) → ℂ} {b : Fin m → ℂ}
    {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} {lam : Fin (m + 1) → ℂ}
    (hR : IsCanonicalEigenbasis R) (hT : tridiagMat a b = R * Matrix.diagonal lam * R⁻¹) :
    triMomentMapC m (packAB m (a, b)) =
      specMomentMapC m (packRLam m (fun j : Fin m ↦ R 0 j.castSucc, lam)) := by
  ext k
  rw [triMomentMapC_apply, ContinuousLinearEquiv.symm_apply_apply,
    specMomentMapC_apply, ContinuousLinearEquiv.symm_apply_apply,
    fullWeightsC_first_row_of_isCanonicalEigenbasis hR]
  exact tridiagMat_pow_zero_zero_eq_moment hR hT (k.1 + 1)

/-- `specMomentMapC m` is globally `ℂ`-differentiable on `Fin (2 * m + 1) → ℂ`. -/
theorem differentiable_specMomentMapC (m : ℕ) : Differentiable ℂ (specMomentMapC m) := by
  refine differentiable_pi.mpr fun k ↦ Differentiable.fun_sum fun i _ ↦ ?_
  have hr : Differentiable ℂ (fun u : Fin (2 * m + 1) → ℂ ↦
      fullWeightsC ((packRLam m).symm u).1 i) := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [fullWeightsC_last, packRLam_symm_fst]
      exact (differentiable_const 1).sub
        (Differentiable.fun_sum fun j _ ↦ differentiable_apply _)
    · simp only [fullWeightsC_castSucc, packRLam_symm_fst]
      exact differentiable_apply _
  have hlam : Differentiable ℂ (fun u : Fin (2 * m + 1) → ℂ ↦
      ((packRLam m).symm u).2 i ^ (k.1 + 1)) := by
    simp only [packRLam_symm_snd]
    exact (differentiable_apply _).pow (k.1 + 1)
  exact hr.mul hlam

private lemma hasDerivAt_sum_update_mul {n : ℕ} (f w : Fin n → ℂ) (j : Fin n) (z : ℂ) :
    HasDerivAt (fun t : ℂ ↦ ∑ l : Fin n, Function.update f j t l * w l) (w j) z := by
  have hterm (l : Fin n) : HasDerivAt (fun t : ℂ ↦ Function.update f j t l * w l)
      (if l = j then w j else 0) z := by
    by_cases hlj : l = j
    · subst hlj; simpa using (hasDerivAt_id' z).mul_const (w l)
    · simp [hlj, hasDerivAt_const]
  simpa using HasDerivAt.fun_sum (u := Finset.univ) fun l _ ↦ hterm l

/-- Standard-basis matrix representation of `fderiv ℂ (specMomentMapC m) u`: equals
`forresterConfluentMat lam` right-multiplied by the diagonal matrix with `1` in the first `m`
entries and `fullWeightsC r'` in the last `m + 1` entries. -/
theorem toMatrix_fderiv_specMomentMapC (m : ℕ) (u : Fin (2 * m + 1) → ℂ) :
    LinearMap.toMatrix (Pi.basisFun ℂ (Fin (2 * m + 1))) (Pi.basisFun ℂ (Fin (2 * m + 1)))
        (fderiv ℂ (specMomentMapC m) u).toLinearMap =
      forresterConfluentMat ((packRLam m).symm u).2 *
        Matrix.diagonal (fun c : Fin (2 * m + 1) ↦
          if _ : c.val < m then 1
          else fullWeightsC ((packRLam m).symm u).1 ⟨c.val - m, by omega⟩) := by
  let r' := ((packRLam m).symm u).1
  let lam := ((packRLam m).symm u).2
  let r := fullWeightsC r'
  ext k c
  rw [toMatrix_fderiv_pi_apply_complex (differentiable_specMomentMapC m u) k c,
    Matrix.mul_diagonal, forresterConfluentMat_apply]
  by_cases hc : c.val < m
  · simp only [hc, ↓reduceDIte, mul_one]
    let j : Fin m := ⟨c.val, hc⟩
    have hcj : c = ⟨j.1, by omega⟩ := Fin.ext rfl
    have hfun : (fun t : ℂ ↦ specMomentMapC m (Function.update u c t) k) =
        fun t ↦ (∑ l : Fin m, Function.update r' j t l * lam l.castSucc ^ (k.1 + 1)) +
          (1 - ∑ l : Fin m, Function.update r' j t l) * lam (Fin.last m) ^ (k.1 + 1) := by
      funext t
      have hlam_eq : ((packRLam m).symm (Function.update u c t)).2 = lam := by
        ext i; simp [lam, Function.update_of_ne
          (by intro h; have := congrArg Fin.val h; dsimp at this; omega :
            (⟨m + i.1, by omega⟩ : Fin (2 * m + 1)) ≠ c)]
      have hr'_eq : ((packRLam m).symm (Function.update u c t)).1 = Function.update r' j t := by
        ext l; by_cases hlj : l = j
        · subst hlj; simp [hcj]
        · simp [r', hlj, Function.update_of_ne (fun h ↦
            hlj (Fin.ext (congrArg (Fin.val (n := 2 * m + 1)) h)) :
            (⟨l.1, by omega⟩ : Fin (2 * m + 1)) ≠ c)]
      rw [specMomentMapC_apply, hlam_eq, hr'_eq, Fin.sum_univ_castSucc]; simp
    rw [hfun]
    have hsum1 := hasDerivAt_sum_update_mul r' (fun l ↦ lam l.castSucc ^ (k.1 + 1)) j (u c)
    have hsum2 : HasDerivAt (fun t : ℂ ↦ ∑ l : Fin m, Function.update r' j t l) 1 (u c) := by
      simpa using hasDerivAt_sum_update_mul r' (fun _ ↦ 1) j (u c)
    have htot := hsum1.fun_add ((hsum2.const_sub 1).mul_const (lam (Fin.last m) ^ (k.1 + 1)))
    have hj_cast : j.castSucc = ⟨c.val, by omega⟩ := Fin.ext rfl
    rw [htot.deriv, hj_cast]; ring
  · simp only [hc, ↓reduceDIte]
    let i : Fin (m + 1) := ⟨c.val - m, by omega⟩
    have hci : c = ⟨m + i.1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
    have hfun : (fun t : ℂ ↦ specMomentMapC m (Function.update u c t) k) =
        fun t ↦ ∑ s : Fin (m + 1), r s * (if s = i then t else lam s) ^ (k.1 + 1) := by
      funext t; refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hr'_eq : ((packRLam m).symm (Function.update u c t)).1 = r' := by
        ext j; simp [r', Function.update_of_ne
          (by intro h; have := congrArg Fin.val h; dsimp at this; omega :
            (⟨j.1, by omega⟩ : Fin (2 * m + 1)) ≠ c)]
      have hlam_eq : ((packRLam m).symm (Function.update u c t)).2 s =
          if s = i then t else lam s := by
        simp only [packRLam_symm_snd]
        by_cases hsi : s = i
        · subst hsi; simp [hci]
        · simp [lam, hsi, Function.update_of_ne (fun h ↦
            hsi (Fin.ext (by have := congrArg Fin.val h; dsimp [i] at this ⊢; omega)) :
            (⟨m + s.1, by omega⟩ : Fin (2 * m + 1)) ≠ c)]
      rw [hr'_eq, hlam_eq]
    rw [hfun]
    have hterm (s : Fin (m + 1)) : HasDerivAt
        (fun t : ℂ ↦ r s * (if s = i then t else lam s) ^ (k.1 + 1))
        (if s = i then r i * (((k.1 + 1 : ℕ) : ℂ) * lam i ^ k.1) else 0) (u c) := by
      by_cases hsi : s = i
      · subst hsi; simp only [↓reduceIte]
        have hpow : HasDerivAt (fun t : ℂ ↦ t ^ (k.1 + 1))
            (((k.1 + 1 : ℕ) : ℂ) * (u c) ^ k.1) (u c) := by
          simpa using hasDerivAt_pow (k.1 + 1) (u c)
        have huc : u c = lam i := by simp [lam, hci]
        rw [← huc]; exact hpow.const_mul (r i)
      · simp only [hsi, ↓reduceIte]; exact hasDerivAt_const _ _
    have htot : HasDerivAt
        (fun t : ℂ ↦ ∑ s : Fin (m + 1), r s * (if s = i then t else lam s) ^ (k.1 + 1))
        (r i * (((k.1 + 1 : ℕ) : ℂ) * lam i ^ k.1)) (u c) := by
      simpa using HasDerivAt.fun_sum (u := Finset.univ) fun s _ ↦ hterm s
    rw [htot.deriv]; dsimp [r, i]; ring

/-- Exact complex Jacobian determinant of `specMomentMapC m` on `Fin (2 * m + 1) → ℂ`:
`(fderiv ℂ (specMomentMapC m) u).det = (-1) ^ (m * (m - 1) / 2) * (∏ i, r_i) * Δ(lam)^4`. -/
theorem det_fderiv_specMomentMapC (m : ℕ) (u : Fin (2 * m + 1) → ℂ) :
    (fderiv ℂ (specMomentMapC m) u).det =
      (-1 : ℂ) ^ (m * (m - 1) / 2) *
        (∏ i : Fin (m + 1), fullWeightsC ((packRLam m).symm u).1 i) *
          (Matrix.vandermonde ((packRLam m).symm u).2).det ^ 4 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Pi.basisFun ℂ (Fin (2 * m + 1))),
    toMatrix_fderiv_specMomentMapC, Matrix.det_mul, det_forresterConfluentMat_eq,
    Matrix.det_diagonal]
  have hdiag : (∏ c : Fin (2 * m + 1),
        if _ : c.val < m then (1 : ℂ)
        else fullWeightsC ((packRLam m).symm u).1 ⟨c.val - m, by omega⟩) =
      ∏ i : Fin (m + 1), fullWeightsC ((packRLam m).symm u).1 i := by
    rw [← (rLamIndexEquiv m).prod_comp, Fintype.prod_sum_type]
    have h1 : (∏ j : Fin m,
          if _ : (rLamIndexEquiv m (Sum.inl j)).val < m then (1 : ℂ)
          else fullWeightsC ((packRLam m).symm u).1
            ⟨(rLamIndexEquiv m (Sum.inl j)).val - m, by omega⟩) = 1 :=
      Finset.prod_eq_one fun j _ ↦ by simp [j.2]
    have h2 : (∏ i : Fin (m + 1),
          if _ : (rLamIndexEquiv m (Sum.inr i)).val < m then (1 : ℂ)
          else fullWeightsC ((packRLam m).symm u).1
            ⟨(rLamIndexEquiv m (Sum.inr i)).val - m, by omega⟩) =
        ∏ i : Fin (m + 1), fullWeightsC ((packRLam m).symm u).1 i :=
      Finset.prod_congr rfl fun i _ ↦ by
        simp [rLamIndexEquiv_inr, show ¬ (m + i.1 < m) by omega]
    rw [h1, one_mul, h2]
  rw [hdiag]; ring

/-! ### Chain-rule complex and real Lebesgue Jacobians -/

/-- Polynomial-form chain-rule complex Jacobian identity: if `Φ` is `ℂ`-differentiable at `u` and
intertwines `triMomentMapC m` with `specMomentMapC m` near `u`, then
`(∏ j, b_j ^ (2 * j + 1)) * (fderiv ℂ Φ u).det = (∏ i, r_i) * Δ(lam)^4`. -/
theorem det_fderiv_mul_prod_b_eq {m : ℕ} {Φ : (Fin (2 * m + 1) → ℂ) → (Fin (2 * m + 1) → ℂ)}
    {u : Fin (2 * m + 1) → ℂ} (hΦ : DifferentiableAt ℂ Φ u)
    (h_eq : (triMomentMapC m ∘ Φ) =ᶠ[𝓝 u] specMomentMapC m) :
    (∏ j : Fin m, (((packAB m).symm (Φ u)).2 j) ^ (2 * j.val + 1)) * (fderiv ℂ Φ u).det =
      (∏ i : Fin (m + 1), fullWeightsC ((packRLam m).symm u).1 i) *
        (Matrix.vandermonde ((packRLam m).symm u).2).det ^ 4 := by
  have hfderiv : (fderiv ℂ (triMomentMapC m) (Φ u)).comp (fderiv ℂ Φ u) =
      fderiv ℂ (specMomentMapC m) u := by
    rw [← fderiv_comp u (differentiable_triMomentMapC m (Φ u)) hΦ, h_eq.fderiv_eq]
  have hdet : (fderiv ℂ (triMomentMapC m) (Φ u)).det * (fderiv ℂ Φ u).det =
      (fderiv ℂ (specMomentMapC m) u).det := by
    have h := congrArg ContinuousLinearMap.det hfderiv
    change LinearMap.det
        ((fderiv ℂ (triMomentMapC m) (Φ u)).toLinearMap.comp (fderiv ℂ Φ u).toLinearMap) =
      (fderiv ℂ (specMomentMapC m) u).det at h
    rwa [LinearMap.det_comp] at h
  rw [det_fderiv_triMomentMapC, det_fderiv_specMomentMapC] at hdet
  refine mul_left_cancel₀ (pow_ne_zero (m * (m - 1) / 2) (by norm_num : (-1 : ℂ) ≠ 0)) ?_
  linear_combination hdet

/-- Division-form chain-rule complex Jacobian identity: if `Φ` is `ℂ`-differentiable at `u`,
intertwines `triMomentMapC m` with `specMomentMapC m` near `u`, and all subdiagonal coordinates
`b_j` at `Φ u` are nonzero, then
`(fderiv ℂ Φ u).det = (∏ i, r_i) * Δ(lam)^4 / ∏ j, b_j ^ (2 * j + 1)`. -/
theorem det_fderiv_eq_vandermonde_pow_four_div {m : ℕ}
    {Φ : (Fin (2 * m + 1) → ℂ) → (Fin (2 * m + 1) → ℂ)} {u : Fin (2 * m + 1) → ℂ}
    (hΦ : DifferentiableAt ℂ Φ u)
    (h_eq : (triMomentMapC m ∘ Φ) =ᶠ[𝓝 u] specMomentMapC m)
    (hb : ∀ j : Fin m, ((packAB m).symm (Φ u)).2 j ≠ 0) :
    (fderiv ℂ Φ u).det =
      (∏ i : Fin (m + 1), fullWeightsC ((packRLam m).symm u).1 i) *
        (Matrix.vandermonde ((packRLam m).symm u).2).det ^ 4 /
          ∏ j : Fin m, (((packAB m).symm (Φ u)).2 j) ^ (2 * j.val + 1) := by
  rw [eq_div_iff (Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hb j)), mul_comm]
  exact det_fderiv_mul_prod_b_eq hΦ h_eq

/-- Exact simplified complex Jacobian determinant `(fderiv ℂ Φ u).det = (∏ j, b_j) / (∏ i, r_i)`
obtained by combining the moment-map chain rule with the Vandermonde--weight--subdiagonal identity
`Δ(lam)^2 * ∏ i, r_i = ∏ j, b_j ^ (j + 1)`. -/
theorem det_fderiv_eq_prod_b_div_prod_r {m : ℕ}
    {Φ : (Fin (2 * m + 1) → ℂ) → (Fin (2 * m + 1) → ℂ)} {u : Fin (2 * m + 1) → ℂ}
    (hΦ : DifferentiableAt ℂ Φ u)
    (h_eq : (triMomentMapC m ∘ Φ) =ᶠ[𝓝 u] specMomentMapC m)
    (hb : ∀ j : Fin m, ((packAB m).symm (Φ u)).2 j ≠ 0)
    (hvdm : (Matrix.vandermonde ((packRLam m).symm u).2).det ^ 2 *
        (∏ i : Fin (m + 1), fullWeightsC ((packRLam m).symm u).1 i) =
      ∏ j : Fin m, (((packAB m).symm (Φ u)).2 j) ^ (j.val + 1))
    (hr : ∀ i : Fin (m + 1), fullWeightsC ((packRLam m).symm u).1 i ≠ 0) :
    (fderiv ℂ Φ u).det =
      (∏ j : Fin m, ((packAB m).symm (Φ u)).2 j) /
        ∏ i : Fin (m + 1), fullWeightsC ((packRLam m).symm u).1 i := by
  let b := ((packAB m).symm (Φ u)).2
  let r := fullWeightsC ((packRLam m).symm u).1
  let V := (Matrix.vandermonde ((packRLam m).symm u).2).det
  have hb_odd : (∏ j : Fin m, b j ^ (2 * j.val + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hb j)
  rw [eq_div_iff (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hr i)]
  refine mul_left_cancel₀ hb_odd ?_
  have hm := det_fderiv_mul_prod_b_eq hΦ h_eq
  have hsq : (V ^ 2 * ∏ i : Fin (m + 1), r i) ^ 2 =
      (∏ j : Fin m, b j ^ (2 * j.val + 1)) * ∏ j : Fin m, b j := by
    rw [hvdm, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← pow_mul, ← pow_succ]; congr 1; omega
  calc
    (∏ j : Fin m, b j ^ (2 * j.val + 1)) * ((fderiv ℂ Φ u).det * ∏ i : Fin (m + 1), r i)
        = ((∏ j : Fin m, b j ^ (2 * j.val + 1)) * (fderiv ℂ Φ u).det) *
            ∏ i : Fin (m + 1), r i := by ring
    _ = ((∏ i : Fin (m + 1), r i) * V ^ 4) * ∏ i : Fin (m + 1), r i := by rw [hm]
    _ = (V ^ 2 * ∏ i : Fin (m + 1), r i) ^ 2 := by ring
    _ = (∏ j : Fin m, b j ^ (2 * j.val + 1)) * ∏ j : Fin m, b j := hsq

/-- Specialization of `det_fderiv_eq_prod_b_div_prod_r` when `Φ u` admits a canonical eigenbasis
diagonalization `tridiagMat a b = R * Matrix.diagonal lam * R⁻¹` with first row
`R 0 = fullWeightsC r'`. -/
theorem det_fderiv_eq_prod_b_div_prod_r_of_canonical {m : ℕ}
    {Φ : (Fin (2 * m + 1) → ℂ) → (Fin (2 * m + 1) → ℂ)} {u : Fin (2 * m + 1) → ℂ}
    (hΦ : DifferentiableAt ℂ Φ u)
    (h_eq : (triMomentMapC m ∘ Φ) =ᶠ[𝓝 u] specMomentMapC m)
    (hb : ∀ j : Fin m, ((packAB m).symm (Φ u)).2 j ≠ 0)
    {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    (hR : IsCanonicalEigenbasis R)
    (hT : tridiagMat ((packAB m).symm (Φ u)).1 ((packAB m).symm (Φ u)).2 =
      R * Matrix.diagonal ((packRLam m).symm u).2 * R⁻¹)
    (hrow : R 0 = fullWeightsC ((packRLam m).symm u).1) :
    (fderiv ℂ Φ u).det =
      (∏ j : Fin m, ((packAB m).symm (Φ u)).2 j) /
        ∏ i : Fin (m + 1), fullWeightsC ((packRLam m).symm u).1 i :=
  det_fderiv_eq_prod_b_div_prod_r hΦ h_eq hb
    (hrow ▸ vandermonde_sq_mul_prod_r_eq_prod_b hR hT)
    (fun i ↦ congrFun hrow i ▸ first_row_ne_zero_of_tridiagMat hR.1 hT i)

/-- For any map `Φ : (Fin N → ℂ) → (Fin N → ℂ)` that is `ℂ`-differentiable at `u`, its real
Fréchet determinant equals the squared modulus `‖(fderiv ℂ Φ u).det‖ ^ 2` of its complex Fréchet
determinant. -/
theorem det_fderiv_real_eq_norm_sq {N : ℕ} {Φ : (Fin N → ℂ) → (Fin N → ℂ)} {u : Fin N → ℂ}
    (hΦ : DifferentiableAt ℂ Φ u) :
    (fderiv ℝ Φ u).det = ‖(fderiv ℂ Φ u).det‖ ^ 2 := by
  rw [hΦ.fderiv_restrictScalars (𝕜 := ℝ)]
  change ((fderiv ℂ Φ u).toLinearMap.restrictScalars ℝ).det = ‖(fderiv ℂ Φ u).det‖ ^ 2
  rw [LinearMap.det_restrictScalars_eq_normSq, Complex.normSq_eq_norm_sq]

/-- Absolute value of the real Fréchet determinant of a `ℂ`-differentiable map on `Fin N → ℂ`
equals `‖(fderiv ℂ Φ u).det‖ ^ 2`. -/
theorem abs_det_fderiv_real_eq_norm_sq {N : ℕ} {Φ : (Fin N → ℂ) → (Fin N → ℂ)} {u : Fin N → ℂ}
    (hΦ : DifferentiableAt ℂ Φ u) :
    |(fderiv ℝ Φ u).det| = ‖(fderiv ℂ Φ u).det‖ ^ 2 := by
  rw [det_fderiv_real_eq_norm_sq hΦ, abs_of_nonneg (sq_nonneg _)]

/-- Real Cartesian Lebesgue Jacobian formula for any `ℂ`-differentiable map `Φ` intertwining
`triMomentMapC m` and `specMomentMapC m` near `u`:
`|(fderiv ℝ Φ u).det| = (∏ j, ‖b_j‖ ^ 2) / (∏ i, ‖r_i‖ ^ 2)`. -/
theorem abs_det_fderiv_real_eq_prod_norm_sq_div {m : ℕ}
    {Φ : (Fin (2 * m + 1) → ℂ) → (Fin (2 * m + 1) → ℂ)} {u : Fin (2 * m + 1) → ℂ}
    (hΦ : DifferentiableAt ℂ Φ u)
    (h_eq : (triMomentMapC m ∘ Φ) =ᶠ[𝓝 u] specMomentMapC m)
    (hb : ∀ j : Fin m, ((packAB m).symm (Φ u)).2 j ≠ 0)
    (hvdm : (Matrix.vandermonde ((packRLam m).symm u).2).det ^ 2 *
        (∏ i : Fin (m + 1), fullWeightsC ((packRLam m).symm u).1 i) =
      ∏ j : Fin m, (((packAB m).symm (Φ u)).2 j) ^ (j.val + 1))
    (hr : ∀ i : Fin (m + 1), fullWeightsC ((packRLam m).symm u).1 i ≠ 0) :
    |(fderiv ℝ Φ u).det| =
      (∏ j : Fin m, ‖((packAB m).symm (Φ u)).2 j‖ ^ 2) /
        ∏ i : Fin (m + 1), ‖fullWeightsC ((packRLam m).symm u).1 i‖ ^ 2 := by
  rw [abs_det_fderiv_real_eq_norm_sq hΦ, det_fderiv_eq_prod_b_div_prod_r hΦ h_eq hb hvdm hr,
    norm_div, norm_prod, norm_prod, div_pow, Finset.prod_pow, Finset.prod_pow]

/-- Real Cartesian Lebesgue Jacobian formula specialized to a canonical eigenbasis diagonalization
at `Φ u`. -/
theorem abs_det_fderiv_real_eq_prod_norm_sq_div_of_canonical {m : ℕ}
    {Φ : (Fin (2 * m + 1) → ℂ) → (Fin (2 * m + 1) → ℂ)} {u : Fin (2 * m + 1) → ℂ}
    (hΦ : DifferentiableAt ℂ Φ u)
    (h_eq : (triMomentMapC m ∘ Φ) =ᶠ[𝓝 u] specMomentMapC m)
    (hb : ∀ j : Fin m, ((packAB m).symm (Φ u)).2 j ≠ 0)
    {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    (hR : IsCanonicalEigenbasis R)
    (hT : tridiagMat ((packAB m).symm (Φ u)).1 ((packAB m).symm (Φ u)).2 =
      R * Matrix.diagonal ((packRLam m).symm u).2 * R⁻¹)
    (hrow : R 0 = fullWeightsC ((packRLam m).symm u).1) :
    |(fderiv ℝ Φ u).det| =
      (∏ j : Fin m, ‖((packAB m).symm (Φ u)).2 j‖ ^ 2) /
        ∏ i : Fin (m + 1), ‖fullWeightsC ((packRLam m).symm u).1 i‖ ^ 2 := by
  rw [abs_det_fderiv_real_eq_norm_sq hΦ,
    det_fderiv_eq_prod_b_div_prod_r_of_canonical hΦ h_eq hb hR hT hrow,
    norm_div, norm_prod, norm_prod, div_pow, Finset.prod_pow, Finset.prod_pow]

end Papers.arxiv_2305_13184

end
