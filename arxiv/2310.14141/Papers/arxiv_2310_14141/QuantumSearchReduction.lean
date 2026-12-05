module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro H. G. Lugão, Renato Portugal,
   "Quantum search by continuous-time quantum walk on t-designs", arXiv:2310.14141 (v1),
   https://arxiv.org/abs/2310.14141v1, DOI: https://doi.org/10.1007/s11128-024-04355-4. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_14141.QuantumSearchSetup
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Continuous-Time Quantum Search: Exact 4×4 Invariant-Subspace Reduction

This module builds on `Papers.arxiv_2310_14141.QuantumSearchSetup` and proves the exact
4-dimensional invariant-subspace unitary reduction for spectrally row-balanced marked sets `W`,
together with global Lipschitz time-perturbation bounds for `reducedSuccessProb` and
`searchSuccessProb`.

## Main declarations

- `Papers.arxiv_2310_14141.IsSpectrallyRowBalanced`, `isSpectrallyRowBalanced_def`
- `reducedSearchHamiltonian`, `reducedSearchHamiltonian_def`, `reducedSearchHamiltonian_apply`,
  `reducedSearchHamiltonian_isSymm`, `reducedSearchHamiltonianC_isHermitian`
- `reducedSearchState`, `reducedSearchState_def`, `sum_norm_sq_reducedSearchState_eq_one`
- `reducedSuccessProb`, `reducedSuccessProb_def`, `reducedSuccessProb_nonneg`,
  `reducedSuccessProb_le_one`
- `searchSuccessProb_eq_reducedSuccessProb`
- `abs_reducedSuccessProb_sub_le`, `abs_searchSuccessProb_sub_le`

## Source correspondence

Corresponds to the exact 4-dimensional invariant-subspace reduction and time-sensitivity analysis
for Section 3 of Lugão and Portugal (arXiv:2310.14141v1,
`sn-article.tex`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_14141

open scoped Matrix ComplexConjugate

section ReducedFourDim

/-- Row-balance condition on a marked subset `W`: every spectral projection `E_l` has constant
row sum `μ_l ≥ 0` over `W`. -/
def IsSpectrallyRowBalanced {V : Type*} (E : Fin 4 → Matrix V V ℝ)
    (W : Finset V) (μ : Fin 4 → ℝ) : Prop :=
  (∀ l, 0 ≤ μ l) ∧ ∀ l (w : W), ∑ w' : W, E l w.1 w'.1 = μ l

/-- Unfolding characterization of `IsSpectrallyRowBalanced`. -/
theorem isSpectrallyRowBalanced_def {V : Type*} (E : Fin 4 → Matrix V V ℝ)
    (W : Finset V) (μ : Fin 4 → ℝ) :
    IsSpectrallyRowBalanced E W μ ↔
      (∀ l, 0 ≤ μ l) ∧ ∀ l (w : W), ∑ w' : W, E l w.1 w'.1 = μ l :=
  Iff.rfl

/-- Reduced `4 × 4` real symmetric search Hamiltonian on the 4-dimensional invariant subspace:
`(H_{\mathrm{red}})_{l, l'} = -γ φ_l δ_{l, l'} - √μ_l √μ_{l'}`. -/
noncomputable def reducedSearchHamiltonian (φ μ : Fin 4 → ℝ) (γ : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal (fun l ↦ -γ * φ l) -
    Matrix.of fun l l' ↦ Real.sqrt (μ l) * Real.sqrt (μ l')

/-- Definitional expansion of `reducedSearchHamiltonian`. -/
theorem reducedSearchHamiltonian_def (φ μ : Fin 4 → ℝ) (γ : ℝ) :
    reducedSearchHamiltonian φ μ γ =
      Matrix.diagonal (fun l ↦ -γ * φ l) -
        Matrix.of fun l l' ↦ Real.sqrt (μ l) * Real.sqrt (μ l') := by rfl

/-- Entrywise evaluation of `reducedSearchHamiltonian`. -/
@[simp, grind =]
theorem reducedSearchHamiltonian_apply (φ μ : Fin 4 → ℝ) (γ : ℝ) (l l' : Fin 4) :
    reducedSearchHamiltonian φ μ γ l l' =
      (if l = l' then -γ * φ l else 0) - Real.sqrt (μ l) * Real.sqrt (μ l') := by
  rw [reducedSearchHamiltonian_def, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply]

/-- `reducedSearchHamiltonian φ μ γ` is symmetric. -/
theorem reducedSearchHamiltonian_isSymm (φ μ : Fin 4 → ℝ) (γ : ℝ) :
    (reducedSearchHamiltonian φ μ γ).IsSymm := by
  ext l l'
  simp only [Matrix.transpose_apply, reducedSearchHamiltonian_apply]
  by_cases h : l = l'
  · subst h; ring
  · simp only [h, Ne.symm h, ↓reduceIte]; ring

/-- Complexified `reducedSearchHamiltonian φ μ γ` is Hermitian. -/
theorem reducedSearchHamiltonianC_isHermitian (φ μ : Fin 4 → ℝ) (γ : ℝ) :
    ((reducedSearchHamiltonian φ μ γ).map Complex.ofRealHom).IsHermitian :=
  isHermitian_map_ofReal (reducedSearchHamiltonian φ μ γ) (reducedSearchHamiltonian_isSymm φ μ γ)

/-- Reduced `4`-component complex state `exp(-i t H_{\mathrm{red}}) e_0` at time `t`. -/
noncomputable def reducedSearchState (φ μ : Fin 4 → ℝ) (γ t : ℝ) : Fin 4 → ℂ :=
  NormedSpace.exp
      ((-Complex.I * (t : ℂ)) • (reducedSearchHamiltonian φ μ γ).map Complex.ofRealHom) *ᵥ
    Pi.single 0 1

/-- Definitional expansion of `reducedSearchState`. -/
theorem reducedSearchState_def (φ μ : Fin 4 → ℝ) (γ t : ℝ) :
    reducedSearchState φ μ γ t =
      NormedSpace.exp
          ((-Complex.I * (t : ℂ)) • (reducedSearchHamiltonian φ μ γ).map Complex.ofRealHom) *ᵥ
        Pi.single 0 1 := by rfl

/-- Unitarity of the reduced `4 × 4` evolution: `∑ l, ‖reducedSearchState φ μ γ t l‖² = 1`. -/
theorem sum_norm_sq_reducedSearchState_eq_one (φ μ : Fin 4 → ℝ) (γ t : ℝ) :
    ∑ l : Fin 4, ‖reducedSearchState φ μ γ t l‖ ^ 2 = 1 := by
  let HredC := (reducedSearchHamiltonian φ μ γ).map Complex.ofRealHom
  let Ured := NormedSpace.exp ((-Complex.I * (t : ℂ)) • HredC)
  have hUred : Uredᴴ * Ured = 1 := by
    rw [exp_neg_I_smul_conjTranspose (reducedSearchHamiltonianC_isHermitian φ μ γ),
      ← exp_neg_I_smul_add, neg_add_cancel]
    simp
  rw [reducedSearchState_def]
  change ∑ l : Fin 4, ‖(Ured *ᵥ Pi.single 0 (1 : ℂ)) l‖ ^ 2 = 1
  rw [sum_norm_sq_unitary_mulVec hUred, Finset.sum_eq_single 0]
  · simp
  · intro l _ hl; simp [hl]
  · intro h0; exact absurd (Finset.mem_univ 0) h0

/-- Reduced `4 × 4` search success probability `|∑ l, √μ_l · (reducedSearchState φ μ γ t)_l|²`. -/
noncomputable def reducedSuccessProb (φ μ : Fin 4 → ℝ) (γ t : ℝ) : ℝ :=
  ‖∑ l : Fin 4, (Real.sqrt (μ l) : ℂ) * reducedSearchState φ μ γ t l‖ ^ 2

/-- Definitional expansion of `reducedSuccessProb`. -/
theorem reducedSuccessProb_def (φ μ : Fin 4 → ℝ) (γ t : ℝ) :
    reducedSuccessProb φ μ γ t =
      ‖∑ l : Fin 4, (Real.sqrt (μ l) : ℂ) * reducedSearchState φ μ γ t l‖ ^ 2 := by rfl

/-- Nonnegativity of `reducedSuccessProb`. -/
theorem reducedSuccessProb_nonneg (φ μ : Fin 4 → ℝ) (γ t : ℝ) :
    0 ≤ reducedSuccessProb φ μ γ t := by
  rw [reducedSuccessProb_def]; exact sq_nonneg _

/-- Upper bound `reducedSuccessProb φ μ γ t ≤ 1` when `∑ l, μ l = 1` and `∀ l, 0 ≤ μ l`. -/
theorem reducedSuccessProb_le_one (φ μ : Fin 4 → ℝ) (γ t : ℝ)
    (hμ_nonneg : ∀ l : Fin 4, 0 ≤ μ l) (hμ_sum : ∑ l : Fin 4, μ l = 1) :
    reducedSuccessProb φ μ γ t ≤ 1 := by
  rw [reducedSuccessProb_def]
  have hcs : ‖∑ l : Fin 4, (Real.sqrt (μ l) : ℂ) * reducedSearchState φ μ γ t l‖ ^ 2 ≤
      (∑ l : Fin 4, ‖(Real.sqrt (μ l) : ℂ)‖ ^ 2) *
        (∑ l : Fin 4, ‖reducedSearchState φ μ γ t l‖ ^ 2) := by
    calc
      ‖∑ l : Fin 4, (Real.sqrt (μ l) : ℂ) * reducedSearchState φ μ γ t l‖ ^ 2
          ≤ (∑ l : Fin 4, ‖(Real.sqrt (μ l) : ℂ) * reducedSearchState φ μ γ t l‖) ^ 2 := by
            gcongr; exact norm_sum_le _ _
      _ = (∑ l : Fin 4, ‖(Real.sqrt (μ l) : ℂ)‖ * ‖reducedSearchState φ μ γ t l‖) ^ 2 := by
            simp_rw [norm_mul]
      _ ≤ (∑ l : Fin 4, ‖(Real.sqrt (μ l) : ℂ)‖ ^ 2) *
            (∑ l : Fin 4, ‖reducedSearchState φ μ γ t l‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hmu_sq : ∑ l : Fin 4, ‖(Real.sqrt (μ l) : ℂ)‖ ^ 2 = 1 := by
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    simp_rw [Real.sq_sqrt (hμ_nonneg _)]; exact hμ_sum
  rw [hmu_sq, sum_norm_sq_reducedSearchState_eq_one, mul_one] at hcs; exact hcs

private lemma exp_intertwine_mul {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (M₁ : Matrix m m ℂ) (M₂ : Matrix n n ℂ) (Q : Matrix m n ℂ) (hMQ : M₁ * Q = Q * M₂) :
    NormedSpace.exp M₁ * Q = Q * NormedSpace.exp M₂ := by
  open scoped Matrix.Norms.Operator in
  rw [congrFun (NormedSpace.exp_eq_tsum ℂ) M₁, congrFun (NormedSpace.exp_eq_tsum ℂ) M₂]
  let mulRightQ : Matrix m m ℂ →L[ℂ] Matrix m n ℂ :=
    ⟨{ toFun := fun A ↦ A * Q, map_add' := fun A B ↦ Matrix.add_mul A B Q,
       map_smul' := fun c A ↦ Matrix.smul_mul c A Q },
     LinearMap.continuous_of_finiteDimensional _⟩
  let mulLeftQ : Matrix n n ℂ →L[ℂ] Matrix m n ℂ :=
    ⟨{ toFun := fun B ↦ Q * B, map_add' := fun A B ↦ Matrix.mul_add Q A B,
       map_smul' := fun c A ↦ Matrix.mul_smul Q c A },
     LinearMap.continuous_of_finiteDimensional _⟩
  have h1 := mulRightQ.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℂ) M₁)
  have h2 := mulLeftQ.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℂ) M₂)
  dsimp only [mulRightQ, mulLeftQ, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
    at h1 h2
  rw [h1, h2]
  refine tsum_congr fun k ↦ ?_
  simp only [Matrix.smul_mul, Matrix.mul_smul]
  congr 1; induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, Matrix.mul_assoc, hMQ, ← Matrix.mul_assoc, ih,
      Matrix.mul_assoc]

private lemma inv_sqrt_mul_self_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt (a * b))⁻¹ * b = (Real.sqrt a)⁻¹ * Real.sqrt b := by
  by_cases hb0 : b = 0
  · simp [hb0]
  · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    have hsqrt_ne : Real.sqrt b ≠ 0 := Real.sqrt_ne_zero'.mpr hb_pos
    rw [Real.sqrt_mul ha, mul_inv]
    calc
      ((Real.sqrt a)⁻¹ * (Real.sqrt b)⁻¹) * b
          = (Real.sqrt a)⁻¹ * ((Real.sqrt b)⁻¹ * (Real.sqrt b * Real.sqrt b)) := by
            conv_lhs => rhs; rw [← Real.mul_self_sqrt hb]
            ring
      _ = (Real.sqrt a)⁻¹ * Real.sqrt b := by
            rw [← mul_assoc ((Real.sqrt b)⁻¹), inv_mul_cancel₀ hsqrt_ne, one_mul]

/-- **Exact 4×4 invariant-subspace unitary reduction**: whenever `W.Nonempty`, `(φ, E)` is a
4-eigenvalue orthogonal spectral decomposition of `G`, `E_0 = |V|⁻¹ J`, and `W` is spectrally
row-balanced with weights `μ`, the full search success probability at any time `t : ℝ` equals
the 4-dimensional reduced success probability `reducedSuccessProb φ μ γ t`. -/
theorem searchSuccessProb_eq_reducedSuccessProb {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {W : Finset V} (hW : Finset.Nonempty W)
    {φ μ : Fin 4 → ℝ} {E : Fin 4 → Matrix V V ℝ} (hdecomp : IsSpectralDecomp4 G φ E)
    (hE0 : E 0 = (Fintype.card V : ℝ)⁻¹ • Matrix.of fun _ _ ↦ 1)
    (hbal : IsSpectrallyRowBalanced E W μ) (γ t : ℝ) :
    searchSuccessProb G γ W t = reducedSuccessProb φ μ γ t := by
  have hNonempty : Nonempty V := ⟨hW.choose⟩
  have hcardV : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcardW : (W.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW.card_ne_zero
  let indW : V → ℝ := fun u ↦ if u ∈ W then 1 else 0
  let v : Fin 4 → (V → ℝ) := fun l ↦ E l *ᵥ indW
  have hv_row : ∀ l : Fin 4, ∀ u ∈ W, v l u = μ l := fun l u hu ↦ by
    simp only [v, Matrix.mulVec, dotProduct, indW, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_coe_sort W]
    exact hbal.2 l ⟨u, hu⟩
  have hv_zero_of_mu : ∀ l : Fin 4, μ l = 0 → v l = 0 := fun l hμl ↦ by
    have hnorm : v l ⬝ᵥ v l = 0 := by
      have hkl : v l ⬝ᵥ v l = indW ⬝ᵥ (E l *ᵥ indW) := by
        dsimp only [v]
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (hdecomp.symm l).eq,
          Matrix.mulVec_mulVec, hdecomp.idem l, dotProduct_comm]
      rw [hkl]
      simp only [dotProduct, indW, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem,
        Finset.univ_inter]
      exact Finset.sum_eq_zero fun u hu ↦ by simpa [v, hμl] using hv_row l u hu
    ext u
    have hsq_le : (v l u) ^ 2 ≤ v l ⬝ᵥ v l := by
      simp only [dotProduct, ← sq]
      exact Finset.single_le_sum (fun y _ ↦ sq_nonneg (v l y)) (Finset.mem_univ u)
    exact sq_eq_zero_iff.mp (le_antisymm (hnorm ▸ hsq_le) (sq_nonneg _))
  let Q : Matrix V (Fin 4) ℝ :=
    Matrix.of fun u l ↦ (Real.sqrt ((W.card : ℝ) * μ l))⁻¹ * v l u
  have hQ_mul_sqrt : ∀ u : V, ∑ l : Fin 4, Q u l * Real.sqrt (μ l) =
      (Real.sqrt (W.card : ℝ))⁻¹ * indW u := fun u ↦ by
    have hterm : ∀ l : Fin 4, Q u l * Real.sqrt (μ l) = (Real.sqrt (W.card : ℝ))⁻¹ * v l u := by
      intro l; simp only [Q, Matrix.of_apply]
      by_cases hμl : μ l = 0
      · simp [hμl, congrFun (hv_zero_of_mu l hμl) u]
      · have hμl_pos : 0 < μ l := lt_of_le_of_ne (hbal.1 l) (Ne.symm hμl)
        rw [Real.sqrt_mul (Nat.cast_nonneg W.card)]
        field_simp [Real.sqrt_ne_zero'.mpr hμl_pos]
    rw [Finset.sum_congr rfl fun l _ ↦ hterm l, ← Finset.mul_sum]; congr 1
    simpa [v] using congrFun (by rw [← Matrix.sum_mulVec, hdecomp.sum_eq_one, Matrix.one_mulVec] :
      (∑ l : Fin 4, E l *ᵥ indW) = indW) u
  have hPQ : markedProjMatrix V W * Q =
      Matrix.of fun u l ↦ (Real.sqrt (W.card : ℝ))⁻¹ * indW u * Real.sqrt (μ l) := by
    ext u l; rw [Matrix.mul_apply, Matrix.of_apply]
    have hrow : ∑ x : V, markedProjMatrix V W u x * Q x l = markedProjMatrix V W u u * Q u l :=
      Finset.sum_eq_single u (fun x _ hxu ↦ by simp [markedProjMatrix_apply, hxu.symm])
        (fun hu ↦ absurd (Finset.mem_univ u) hu)
    rw [hrow]; simp only [markedProjMatrix_apply, ↓reduceIte]
    by_cases hu : u ∈ W
    · simp only [hu, ↓reduceIte, one_mul, indW, Q, Matrix.of_apply, hv_row l u hu]
      rw [inv_sqrt_mul_self_eq (Nat.cast_nonneg W.card) (hbal.1 l)]; ring
    · simp [hu, indW]
  have hAQ : G.adjMatrix ℝ * Q = Q * Matrix.diagonal φ := by
    ext u l; rw [Matrix.mul_apply, Matrix.mul_apply]
    have hcol : ∑ x : Fin 4, Q u x * Matrix.diagonal φ x l = Q u l * φ l := by
      rw [Finset.sum_eq_single l]
      · simp
      · intro x _ hxl; simp [hxl]
      · intro hl; exact absurd (Finset.mem_univ l) hl
    rw [hcol]; simp only [Q, Matrix.of_apply]
    have hAv : (G.adjMatrix ℝ *ᵥ v l) u = φ l * v l u := by
      have hmul : G.adjMatrix ℝ * E l = φ l • E l := by
        rw [hdecomp.adj_eq, Finset.sum_mul, Finset.sum_eq_single l]
        · rw [smul_mul_assoc, hdecomp.idem l]
        · intro k _ hkl; rw [smul_mul_assoc, hdecomp.ortho hkl, smul_zero]
        · intro hl; exact absurd (Finset.mem_univ l) hl
      simpa [v] using congrFun (by rw [Matrix.mulVec_mulVec, hmul, Matrix.smul_mulVec] :
        G.adjMatrix ℝ *ᵥ (E l *ᵥ indW) = φ l • (E l *ᵥ indW)) u
    have hsum : ∑ x : V, G.adjMatrix ℝ u x * ((Real.sqrt ((W.card : ℝ) * μ l))⁻¹ * v l x) =
        (Real.sqrt ((W.card : ℝ) * μ l))⁻¹ * (G.adjMatrix ℝ *ᵥ v l) u := by
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsum, hAv]; ring
  have hHQ : searchHamiltonian G γ W * Q = Q * reducedSearchHamiltonian φ μ γ := by
    rw [searchHamiltonian_def, reducedSearchHamiltonian_def, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, hAQ, ← Matrix.mul_smul, ← Matrix.diagonal_smul, hPQ]
    congr 1; ext u l'
    rw [Matrix.of_apply, Matrix.mul_apply]
    have hsum : ∑ l : Fin 4,
        Q u l * Matrix.of (fun l l' ↦ Real.sqrt (μ l) * Real.sqrt (μ l')) l l' =
        (∑ l : Fin 4, Q u l * Real.sqrt (μ l)) * Real.sqrt (μ l') := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [Matrix.of_apply, mul_assoc]
    rw [hsum, hQ_mul_sqrt u]
  have hμ0 : μ 0 = (W.card : ℝ) / (Fintype.card V : ℝ) := by
    have hw0 := hbal.2 0 ⟨hW.choose, hW.choose_spec⟩
    simp only [hE0, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at hw0
    rw [← hw0, div_eq_mul_inv]
  have hinit : Q *ᵥ Pi.single 0 (1 : ℝ) = uniformInitialState V := by
    ext u; rw [Matrix.mulVec_single_one]
    simp only [Q, Matrix.col_apply, Matrix.of_apply, uniformInitialState_apply]
    have hv0 : v 0 u = (W.card : ℝ) / (Fintype.card V : ℝ) := by
      simp only [v, hE0, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        mul_one, indW, mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
        nsmul_eq_mul, div_eq_mul_inv]
    have hsq : (W.card : ℝ) * ((W.card : ℝ) / (Fintype.card V : ℝ)) =
        ((W.card : ℝ) / Real.sqrt (Fintype.card V)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
    rw [hv0, hμ0, hsq, Real.sqrt_sq (by positivity), inv_div]
    have hsqrt_ne : Real.sqrt (Fintype.card V) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    field_simp [hcardW, hcardV, hsqrt_ne]
    exact Real.sq_sqrt (Nat.cast_nonneg _)
  let QC : Matrix V (Fin 4) ℂ := Q.map Complex.ofRealHom
  have hHQC : ((-Complex.I * (t : ℂ)) • searchHamiltonianC G γ W) * QC =
      QC * ((-Complex.I * (t : ℂ)) • (reducedSearchHamiltonian φ μ γ).map Complex.ofRealHom) := by
    rw [Matrix.smul_mul, Matrix.mul_smul]; congr 1; ext u l
    have h := congrFun (congrFun hHQ u) l
    simp only [Matrix.mul_apply, searchHamiltonianC_apply, QC, Matrix.map_apply,
      Complex.ofRealHom_eq_coe] at h ⊢
    exact_mod_cast h
  have hexp := exp_intertwine_mul _ _ QC hHQC
  have hstate : searchState G γ W t = QC *ᵥ reducedSearchState φ μ γ t := by
    rw [searchState_def, reducedSearchState_def, Matrix.mulVec_mulVec, ← hexp,
      ← Matrix.mulVec_mulVec]; congr 1; ext u
    have hu : Q u 0 = uniformInitialState V u := by
      simpa [Matrix.mulVec_single_one] using congrFun hinit u
    simp [QC, uniformInitialStateC_apply, hu]
  have hentry : ∀ w ∈ W, searchState G γ W t w =
      (((Real.sqrt (W.card : ℝ))⁻¹ : ℝ) : ℂ) *
        ∑ l : Fin 4, (Real.sqrt (μ l) : ℂ) * reducedSearchState φ μ γ t l := fun w hw ↦ by
    rw [hstate, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hreal : Q w l = (Real.sqrt (W.card : ℝ))⁻¹ * Real.sqrt (μ l) := by
      simp only [Q, Matrix.of_apply, hv_row l w hw]
      exact inv_sqrt_mul_self_eq (Nat.cast_nonneg W.card) (hbal.1 l)
    simp only [QC, Matrix.map_apply, Complex.ofRealHom_eq_coe, hreal, Complex.ofReal_mul, mul_assoc]
  rw [searchSuccessProb_def, reducedSuccessProb_def]
  have hterm : ∀ w ∈ W, searchVertexProb G γ W t w =
      (W.card : ℝ)⁻¹ * ‖∑ l : Fin 4, (Real.sqrt (μ l) : ℂ) * reducedSearchState φ μ γ t l‖ ^ 2 := by
    intro w hw; rw [searchVertexProb_def, hentry w hw, norm_mul, mul_pow]; congr 1
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (Nat.cast_nonneg W.card)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hcardW, one_mul]

private lemma exp_smul_one_fin4 (c : ℂ) :
    NormedSpace.exp (c • (1 : Matrix (Fin 4) (Fin 4) ℂ)) =
      Complex.exp c • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  open scoped Matrix.Norms.Operator in
  let smulOne : ℂ →L[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
    ⟨{ toFun := fun a ↦ a • 1, map_add' := fun a b ↦ add_smul a b 1,
       map_smul' := fun a b ↦ smul_assoc a b 1 },
     LinearMap.continuous_of_finiteDimensional _⟩
  have h1 := smulOne.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℂ) c)
  dsimp only [smulOne, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk] at h1
  rw [congrFun (NormedSpace.exp_eq_tsum ℂ) (c • (1 : Matrix (Fin 4) (Fin 4) ℂ)),
    Complex.exp_eq_exp_ℂ, congrFun (NormedSpace.exp_eq_tsum ℂ) c, h1]
  refine tsum_congr fun k ↦ ?_
  simp only [smul_pow, one_pow, smul_assoc]

/-- **Time-perturbation (Lipschitz) bound for `reducedSuccessProb`**: shifting
`reducedSearchHamiltonian φ μ γ` by `(γ * φ 0) • 1` multiplies `reducedSearchState` by a unit
phase while annihilating the `(0, 0)` diagonal entry, so `(H_red + (γ * φ 0) • 1) *ᵥ e_0 =
-√(μ 0) • √μ`. Consequently, for all `t₁, t₂ : ℝ`,
`|reducedSuccessProb φ μ γ t₁ - reducedSuccessProb φ μ γ t₂| ≤ 2 * √(μ 0) * |t₁ - t₂|`. -/
theorem abs_reducedSuccessProb_sub_le (φ μ : Fin 4 → ℝ) (γ t₁ t₂ : ℝ)
    (hμ_nonneg : ∀ l : Fin 4, 0 ≤ μ l) (hμ_sum : ∑ l : Fin 4, μ l = 1) :
    |reducedSuccessProb φ μ γ t₁ - reducedSuccessProb φ μ γ t₂| ≤
      2 * Real.sqrt (μ 0) * |t₁ - t₂| := by
  open scoped Matrix.Norms.Operator in
  let H' : Matrix (Fin 4) (Fin 4) ℝ :=
    reducedSearchHamiltonian φ μ γ + (γ * φ 0) • (1 : Matrix (Fin 4) (Fin 4) ℝ)
  have hH'_symm : H'.IsSymm :=
    (reducedSearchHamiltonian_isSymm φ μ γ).add (Matrix.isSymm_one.smul (γ * φ 0))
  let H'C : Matrix (Fin 4) (Fin 4) ℂ := H'.map Complex.ofRealHom
  have hH'C_herm : H'C.IsHermitian := isHermitian_map_ofReal H' hH'_symm
  let X : Matrix (Fin 4) (Fin 4) ℂ := (-Complex.I) • H'C
  let wC : Fin 4 → ℂ := fun l ↦ (Real.sqrt (μ l) : ℂ)
  let e0 : Fin 4 → ℂ := Pi.single 0 1
  let L : Matrix (Fin 4) (Fin 4) ℂ →L[ℝ] ℂ :=
    ⟨{ toFun := fun A ↦ ∑ l : Fin 4, wC l * (A *ᵥ e0) l
       map_add' := fun A B ↦ by
         simp only [Matrix.add_mulVec, Pi.add_apply, mul_add, Finset.sum_add_distrib]
       map_smul' := fun r A ↦ by
         simp only [RingHom.id_apply, Complex.real_smul, Finset.mul_sum]
         refine Finset.sum_congr rfl fun l _ ↦ ?_
         have hr : r • A = (r : ℂ) • A := by ext i j; simp [Complex.real_smul]
         rw [hr, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]; ring },
     LinearMap.continuous_of_finiteDimensional _⟩
  let g : ℝ → ℂ := L ∘ fun t : ℝ ↦ NormedSpace.exp (t • X)
  have ht_smul : ∀ t : ℝ, t • X = (-Complex.I * (t : ℂ)) • H'C := fun t ↦ by
    ext i j; simp only [X, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]; ring
  have hg_prob : ∀ t : ℝ, reducedSuccessProb φ μ γ t = ‖g t‖ ^ 2 := fun t ↦ by
    let c : ℂ := Complex.I * (t : ℂ) * ((γ * φ 0 : ℝ) : ℂ)
    have hsplit : (-Complex.I * (t : ℂ)) • (reducedSearchHamiltonian φ μ γ).map Complex.ofRealHom =
        t • X + c • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
      ext i j
      simp only [H', H'C, X, c, Matrix.smul_apply, Matrix.add_apply, Matrix.map_apply,
        Complex.ofRealHom_eq_coe, Complex.real_smul, smul_eq_mul, Matrix.one_apply]
      split_ifs <;> push_cast <;> ring
    have hexp : NormedSpace.exp
        ((-Complex.I * (t : ℂ)) • (reducedSearchHamiltonian φ μ γ).map Complex.ofRealHom) =
        Complex.exp c • NormedSpace.exp (t • X) := by
      rw [hsplit, Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right c),
        exp_smul_one_fin4, Matrix.mul_smul, Matrix.mul_one]
    have hamp : (∑ l : Fin 4, wC l * reducedSearchState φ μ γ t l) = Complex.exp c * g t := by
      simp only [reducedSearchState_def, hexp, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
        g, Function.comp_apply, L, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        e0, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    have hnorm_c : ‖Complex.exp c‖ = 1 := by
      rw [show c = ((t * (γ * φ 0) : ℝ) : ℂ) * Complex.I by simp only [c]; push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [reducedSuccessProb_def, hamp, norm_mul, hnorm_c, one_mul]
  have hXe0 : X *ᵥ e0 = (Complex.I * (Real.sqrt (μ 0) : ℂ)) • wC := by
    ext l
    rw [show X *ᵥ e0 = (-Complex.I) • (H'C *ᵥ e0) from Matrix.smul_mulVec _ _ _,
      Matrix.mulVec_single_one]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.col_apply, H'C, Matrix.map_apply,
      Complex.ofRealHom_eq_coe, H', Matrix.add_apply, reducedSearchHamiltonian_apply,
      Matrix.smul_apply, Matrix.one_apply, wC]
    by_cases hl : l = 0
    · subst hl; simp; ring
    · simp [hl]; ring
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (L (NormedSpace.exp (t • X) * X)) t := fun t ↦
    HasFDerivAt.comp_hasDerivAt t L.hasFDerivAt (hasDerivAt_exp_smul_const X t)
  have hg_deriv_le : ∀ t : ℝ, ‖L (NormedSpace.exp (t • X) * X)‖ ≤ Real.sqrt (μ 0) := fun t ↦ by
    let U' := NormedSpace.exp (t • X)
    have hU'_unit : U'ᴴ * U' = 1 := by
      simp only [U', ht_smul]
      rw [exp_neg_I_smul_conjTranspose hH'C_herm, ← exp_neg_I_smul_add, neg_add_cancel]; simp
    have hval : L (U' * X) =
        (Complex.I * (Real.sqrt (μ 0) : ℂ)) * ∑ l : Fin 4, wC l * (U' *ᵥ wC) l := by
      simp only [L, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        ← Matrix.mulVec_mulVec, hXe0, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    have hcs : ‖∑ l : Fin 4, wC l * (U' *ᵥ wC) l‖ ^ 2 ≤ 1 ^ 2 := by
      have hw_sq : ∑ l : Fin 4, ‖wC l‖ ^ 2 = 1 := by
        simp only [wC, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (hμ_nonneg _)]; exact hμ_sum
      calc
        ‖∑ l : Fin 4, wC l * (U' *ᵥ wC) l‖ ^ 2
            ≤ (∑ l : Fin 4, ‖wC l * (U' *ᵥ wC) l‖) ^ 2 := by gcongr; exact norm_sum_le _ _
        _ = (∑ l : Fin 4, ‖wC l‖ * ‖(U' *ᵥ wC) l‖) ^ 2 := by simp_rw [norm_mul]
        _ ≤ (∑ l : Fin 4, ‖wC l‖ ^ 2) * (∑ l : Fin 4, ‖(U' *ᵥ wC) l‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
        _ = 1 ^ 2 := by rw [sum_norm_sq_unitary_mulVec hU'_unit, hw_sq]; ring
    rw [hval, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (abs_le_of_sq_le_sq' hcs zero_le_one).2
  have hlip : ‖g t₁ - g t₂‖ ≤ Real.sqrt (μ 0) * |t₁ - t₂| := by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hg_deriv t).hasDerivWithinAt) (fun t _ ↦ hg_deriv_le t)
      convex_univ (Set.mem_univ t₂) (Set.mem_univ t₁)
  have hg_le_one : ∀ t : ℝ, ‖g t‖ ≤ 1 := fun t ↦ by
    have hsq : ‖g t‖ ^ 2 ≤ 1 ^ 2 := by
      rw [one_pow, ← hg_prob t]; exact reducedSuccessProb_le_one φ μ γ t hμ_nonneg hμ_sum
    exact (abs_le_of_sq_le_sq' hsq zero_le_one).2
  rw [hg_prob t₁, hg_prob t₂, show ‖g t₁‖ ^ 2 - ‖g t₂‖ ^ 2 =
    (‖g t₁‖ - ‖g t₂‖) * (‖g t₁‖ + ‖g t₂‖) by ring, abs_mul]
  calc
    |‖g t₁‖ - ‖g t₂‖| * |‖g t₁‖ + ‖g t₂‖|
        ≤ ‖g t₁ - g t₂‖ * (1 + 1) := by
          gcongr
          · exact abs_norm_sub_norm_le _ _
          · rw [abs_of_nonneg (by positivity)]; linarith [hg_le_one t₁, hg_le_one t₂]
    _ ≤ (Real.sqrt (μ 0) * |t₁ - t₂|) * 2 := by gcongr; norm_num
    _ = 2 * Real.sqrt (μ 0) * |t₁ - t₂| := by ring

/-- **Full-graph time-perturbation (Lipschitz) bound** for spectrally row-balanced marked
sets: `|searchSuccessProb G γ W t₁ - searchSuccessProb G γ W t₂| ≤ 2 * √(μ 0) * |t₁ - t₂|`. -/
theorem abs_searchSuccessProb_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {W : Finset V} (hW : Finset.Nonempty W)
    {φ μ : Fin 4 → ℝ} {E : Fin 4 → Matrix V V ℝ} (hdecomp : IsSpectralDecomp4 G φ E)
    (hE0 : E 0 = (Fintype.card V : ℝ)⁻¹ • Matrix.of fun _ _ ↦ 1)
    (hbal : IsSpectrallyRowBalanced E W μ) (hμ_sum : ∑ l : Fin 4, μ l = 1) (γ t₁ t₂ : ℝ) :
    |searchSuccessProb G γ W t₁ - searchSuccessProb G γ W t₂| ≤
      2 * Real.sqrt (μ 0) * |t₁ - t₂| := by
  rw [searchSuccessProb_eq_reducedSuccessProb hW hdecomp hE0 hbal γ t₁,
    searchSuccessProb_eq_reducedSuccessProb hW hdecomp hE0 hbal γ t₂]
  exact abs_reducedSuccessProb_sub_le φ μ γ t₁ t₂ hbal.1 hμ_sum

end ReducedFourDim

end Papers.arxiv_2310_14141
