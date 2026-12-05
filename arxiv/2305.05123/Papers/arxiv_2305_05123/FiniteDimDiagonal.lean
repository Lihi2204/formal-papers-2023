module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiya Mori, Peter Å emrl, "Nonexpansive
   and noncontractive mappings on the set of quantum pure states", arXiv:2305.05123,
   https://arxiv.org/abs/2305.05123, DOI: https://doi.org/10.1017/prm.2023.133. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05123.FiniteDimDiagBase

/-!
# Diagonal Classification in Finite Dimension `n ≥ 3`

Formalization of Proposition 3.1 from Section 3 of Michiya Mori and Peter
Šemrl, *"Nonexpansive and noncontractive mappings on the set of quantum pure states"*
(`arXiv:2305.05123v1`), proved under standard Lean axioms. All declarations from
`Papers.arxiv_2305_05123.FiniteDimDiagBase` (including Remark 3.2 `\label{antiunitary}`) are
re-exported.

## Main declarations

- `Papers.arxiv_2305_05123.prop_finite_dim_diagonal` (Proposition 3.1).
- `Papers.arxiv_2305_05123.prop_finite_dim_diagonal_unique_disjoint`
  (combined existence, uniqueness, and mutual exclusivity).

## Source correspondence

- `main.tex` (`arXiv:2305.05123v1`): Proposition 3.1 and Remark 3.2.

## Formalization Notes

None.
-/

public section

open scoped ComplexConjugate InnerProductSpace
open ContinuousLinearMap InnerProductSpace

namespace Papers.arxiv_2305_05123

private lemma circle_mul_conj (c : Circle) : (c : ℂ) * conj (c : ℂ) = 1 := by
  rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]

private noncomputable abbrev diagLIE {n : ℕ} (d : Fin n → Circle) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv (diagUnitary d)

/-! ### Base Case `n = 3` of Proposition 3.1 -/

section BaseCaseDimThree

private abbrev DiagCircleCases {n : ℕ}
    (φ : PureState (EuclideanSpace ℂ (Fin n)) → PureState (EuclideanSpace ℂ (Fin n)))
    (d : Fin n → Circle) : Prop :=
  (∀ P, φ P = unitaryConjPureState (diagLIE d) P) ∨
    (∀ P, φ P = unitaryConjPureState (diagLIE d) (transposePureState P)) ∨
    (∀ P, φ P = unitaryConjPureState (diagLIE d) (entryAbsMap n P))

private lemma pureStateMatrix_fin3_eq_of_upper {A B : PureState (EuclideanSpace ℂ (Fin 3))}
    (h00 : pureStateMatrix A 0 0 = pureStateMatrix B 0 0)
    (h11 : pureStateMatrix A 1 1 = pureStateMatrix B 1 1)
    (h22 : pureStateMatrix A 2 2 = pureStateMatrix B 2 2)
    (h01 : pureStateMatrix A 0 1 = pureStateMatrix B 0 1)
    (h02 : pureStateMatrix A 0 2 = pureStateMatrix B 0 2)
    (h12 : pureStateMatrix A 1 2 = pureStateMatrix B 1 2) : A = B := by
  apply pureStateMatrix_injective; ext i j
  have hsym : ∀ a b : Fin 3, pureStateMatrix A a b = pureStateMatrix B a b →
      pureStateMatrix A b a = pureStateMatrix B b a := fun a b hab ↦ by
    rw [← (pureStateMatrix_isHermitian A).apply b a,
      ← (pureStateMatrix_isHermitian B).apply b a, hab]
  fin_cases i <;> fin_cases j <;>
    (first | exact h00 | exact h01 | exact h02 | exact hsym 0 1 h01 | exact h11 |
      exact h12 | exact hsym 0 2 h02 | exact hsym 1 2 h12 | exact h22)

private lemma three_block_entry_of_perm
    {φ : PureState (EuclideanSpace ℂ (Fin 3)) → PureState (EuclideanSpace ℂ (Fin 3))}
    (hφ : IsNonexpansive φ) (hfix : ∀ j : Fin 3, φ (stdProj 3 j) = stdProj 3 j)
    (σ : Fin (2 + 1) ≃ Fin 3) (f : Circle → Circle)
    (hf : ∀ {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (z : Circle),
      φ (embedPureState ((Fin.castAddEmb 1).trans σ.toEmbedding) (rankOneTwoProj p hp0 hp1 z)) =
        embedPureState ((Fin.castAddEmb 1).trans σ.toEmbedding)
          (rankOneTwoProj p hp0 hp1 (f z)))
    (P : PureState (EuclideanSpace ℂ (Fin 3)))
    {μ₀ μ₁ μ₂ : ℝ} (hμ₀ : 0 ≤ μ₀) (hμ₁ : 0 ≤ μ₁) (ζ : Circle)
    (h00 : pureStateMatrix P (σ 0) (σ 0) = ((μ₀ ^ 2 : ℝ) : ℂ))
    (h11 : pureStateMatrix P (σ 1) (σ 1) = ((μ₁ ^ 2 : ℝ) : ℂ))
    (h22 : pureStateMatrix P (σ 2) (σ 2) = ((μ₂ ^ 2 : ℝ) : ℂ))
    (h01 : pureStateMatrix P (σ 0) (σ 1) = (ζ : ℂ) * (μ₀ : ℂ) * (μ₁ : ℂ)) :
    pureStateMatrix (φ P) (σ 0) (σ 0) = ((μ₀ ^ 2 : ℝ) : ℂ) ∧
    pureStateMatrix (φ P) (σ 1) (σ 1) = ((μ₁ ^ 2 : ℝ) : ℂ) ∧
    pureStateMatrix (φ P) (σ 2) (σ 2) = ((μ₂ ^ 2 : ℝ) : ℂ) ∧
    pureStateMatrix (φ P) (σ 0) (σ 1) = (f ζ : ℂ) * (μ₀ : ℂ) * (μ₁ : ℂ) := by
  let W := permEquiv σ
  let φ' := unitaryConjPureState W.symm ∘ φ ∘ unitaryConjPureState W
  have hφ' : IsNonexpansive φ' :=
    (Isometry.isNonexpansive (isometry_unitaryConjPureState W.symm)).comp
      (hφ.comp (Isometry.isNonexpansive (isometry_unitaryConjPureState W)))
  let P' := unitaryConjPureState W.symm P
  have hP'_entry := pureStateMatrix_unitaryConj_permEquiv_symm σ P
  have hφ_bot : φ' (blockBotPureState 2 1 (stdProj 1 0)) = blockBotPureState 2 1 (stdProj 1 0) :=
    (isometry_unitaryConjPureState W).injective (by
      simp only [φ', Function.comp_apply, W, unitaryConj_permEquiv_symm_self,
        unitaryConj_permEquiv_blockBot, embedPureState_stdProj]; exact hfix _)
  have hφ_top_std : ∀ p hp0 hp1 z,
      φ' (blockTopPureState 2 1 (rankOneTwoProj p hp0 hp1 z)) =
        blockTopPureState 2 1 (rankOneTwoProj p hp0 hp1 (f z)) := fun p hp0 hp1 z ↦
    (isometry_unitaryConjPureState W).injective (by
      simp only [φ', Function.comp_apply, W, unitaryConj_permEquiv_symm_self,
        unitaryConj_permEquiv_blockTop]; exact hf hp0 hp1 z)
  have hback : ∀ i j : Fin (2 + 1),
      pureStateMatrix (φ P) (σ i) (σ j) = pureStateMatrix (φ' P') i j := fun i j ↦ by
    simp [φ', P', W, unitaryConj_permEquiv_symm_self, pureStateMatrix_unitaryConj_permEquiv_symm]
  let lam : ℝ := μ₀ ^ 2 + μ₁ ^ 2
  have h1lam : 1 - lam = μ₂ ^ 2 := by
    have htr : ∑ i : Fin 3, pureStateMatrix P (σ i) (σ i) = 1 := by
      simpa [Matrix.trace] using (σ.sum_comp fun i ↦ pureStateMatrix P i i).trans
        (pureStateMatrix_trace P)
    rw [Fin.sum_univ_three, h00, h11, h22] at htr
    have hr : μ₀ ^ 2 + μ₁ ^ 2 + μ₂ ^ 2 = 1 := by exact_mod_cast htr
    dsimp [lam]; linarith
  have hbot0 : ∀ i j : Fin 1, pureStateMatrix P' (Fin.natAdd 2 i) (Fin.natAdd 2 j) =
      (1 - lam) * pureStateMatrix (stdProj 1 0) i j := fun i j ↦ by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, hP'_entry,
      show σ (Fin.natAdd 2 0) = σ 2 from rfl, h22, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      h1lam, pureStateMatrix_stdProj]; simp
  have h10 : pureStateMatrix P (σ 1) (σ 0) = conj (pureStateMatrix P (σ 0) (σ 1)) :=
    ((pureStateMatrix_isHermitian P).apply (σ 1) (σ 0)).symm
  have h22_out : pureStateMatrix (φ' P') (Fin.natAdd 2 0) (Fin.natAdd 2 0) =
      (1 - lam) * pureStateMatrix (stdProj 1 0) 0 0 →
      pureStateMatrix (φ P) (σ 2) (σ 2) = ((μ₂ ^ 2 : ℝ) : ℂ) := fun h ↦ by
    rw [hback 2 2, show (2 : Fin (2 + 1)) = Fin.natAdd 2 0 from Fin.ext rfl, h,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, h1lam, pureStateMatrix_stdProj]; simp
  by_cases hlam : lam = 0
  · have hμ₀0 : μ₀ = 0 := by nlinarith [sq_nonneg μ₀, sq_nonneg μ₁]
    have hμ₁0 : μ₁ = 0 := by nlinarith [sq_nonneg μ₀, sq_nonneg μ₁]
    have htop0 : ∀ i j : Fin 2, pureStateMatrix P' (Fin.castAdd 1 i) (Fin.castAdd 1 j) =
        lam * pureStateMatrix (stdProj 2 0) i j := fun i j ↦ by
      rw [hP'_entry, hlam, Complex.ofReal_zero, zero_mul]
      fin_cases i <;> fin_cases j <;> simp [Fin.castAdd, h00, h11, h01, h10, hμ₀0, hμ₁0]
    have hrem := remark_additional_block_nonexpansive hφ' htop0 hbot0
      (by simpa [rankOneTwoProj_one] using hφ_top_std 1 zero_le_one le_rfl 1) hφ_bot
    exact ⟨by rw [hback 0 0]; simpa [hlam, hμ₀0] using hrem.1 0 0,
      by rw [hback 1 1]; simpa [hlam, hμ₁0] using hrem.1 1 1, h22_out (hrem.2 0 0),
      by rw [hback 0 1]; simpa [hlam, hμ₀0, hμ₁0] using hrem.1 0 1⟩
  · have hlam_pos : 0 < lam := lt_of_le_of_ne (by positivity) (Ne.symm hlam)
    let p : ℝ := μ₀ ^ 2 / lam
    have hp0 : 0 ≤ p := div_nonneg (sq_nonneg _) hlam_pos.le
    have hp1 : p ≤ 1 := (div_le_one hlam_pos).mpr (by dsimp [lam]; linarith [sq_nonneg μ₁])
    have h1p : 1 - p = μ₁ ^ 2 / lam := by dsimp [p]; field_simp [hlam_pos.ne']; dsimp [lam]; ring
    have hp_mul : lam * p = μ₀ ^ 2 := by dsimp [p]; field_simp [hlam_pos.ne']
    have h1p_mul : lam * (1 - p) = μ₁ ^ 2 := by rw [h1p]; field_simp [hlam_pos.ne']
    have hsqrt : lam * √(p * (1 - p)) = μ₀ * μ₁ := by
      rw [show p * (1 - p) = (μ₀ * μ₁ / lam) ^ 2 by dsimp [p]; rw [h1p]; ring,
        Real.sqrt_sq (div_nonneg (mul_nonneg hμ₀ hμ₁) hlam_pos.le)]; field_simp [hlam_pos.ne']
    have hmul_off : ∀ c : ℂ,
        (lam : ℂ) * (c * (√(p * (1 - p)) : ℂ)) = c * (μ₀ : ℂ) * (μ₁ : ℂ) := fun c ↦ by
      rw [show (lam : ℂ) * (c * (√(p * (1 - p)) : ℂ)) =
        c * ((lam * √(p * (1 - p)) : ℝ) : ℂ) by push_cast; ring, hsqrt]; push_cast; ring
    have htop0 : ∀ i j : Fin 2, pureStateMatrix P' (Fin.castAdd 1 i) (Fin.castAdd 1 j) =
        lam * pureStateMatrix (rankOneTwoProj p hp0 hp1 ζ) i j := fun i j ↦ by
      rw [hP'_entry, pureStateMatrix_rankOneTwoProj]; fin_cases i <;> fin_cases j <;>
        dsimp [Fin.castAdd]
      · rw [h00, rankOneTwoMatrix_apply_zero_zero, ← Complex.ofReal_mul, hp_mul]
      · rw [h01, rankOneTwoMatrix_apply_zero_one, hmul_off]
      · rw [h10, h01, rankOneTwoMatrix_apply_one_zero, map_mul, map_mul,
          Complex.conj_ofReal, Complex.conj_ofReal, hmul_off]
      · rw [h11, rankOneTwoMatrix_apply_one_one, ← Complex.ofReal_mul, h1p_mul]
    have hrem :=
      remark_additional_block_nonexpansive hφ' htop0 hbot0 (hφ_top_std p hp0 hp1 ζ) hφ_bot
    exact ⟨by rw [hback 0 0, show pureStateMatrix (φ' P') 0 0 = _ from hrem.1 0 0,
        pureStateMatrix_rankOneTwoProj, rankOneTwoMatrix_apply_zero_zero, ← Complex.ofReal_mul,
        hp_mul],
      by rw [hback 1 1, show pureStateMatrix (φ' P') 1 1 = _ from hrem.1 1 1,
        pureStateMatrix_rankOneTwoProj, rankOneTwoMatrix_apply_one_one, ← Complex.ofReal_mul,
        h1p_mul],
      h22_out (hrem.2 0 0),
      by rw [hback 0 1, show pureStateMatrix (φ' P') 0 1 = _ from hrem.1 0 1,
        pureStateMatrix_rankOneTwoProj, rankOneTwoMatrix_apply_zero_one, hmul_off]⟩

private lemma getBlockCircleMap
    {φ : PureState (EuclideanSpace ℂ (Fin 3)) → PureState (EuclideanSpace ℂ (Fin 3))}
    (hφ : IsNonexpansive φ) (hfix : ∀ j : Fin 3, φ (stdProj 3 j) = stdProj 3 j)
    (σ : Fin (2 + 1) ≃ Fin 3) :
    ∃ f : Circle → Circle, IsNonexpansive f ∧ ∀ {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
      (z : Circle),
      φ (embedPureState ((Fin.castAddEmb 1).trans σ.toEmbedding) (rankOneTwoProj p hp0 hp1 z)) =
        embedPureState ((Fin.castAddEmb 1).trans σ.toEmbedding)
          (rankOneTwoProj p hp0 hp1 (f z)) := by
  let emb : Fin 2 ↪ Fin 3 := (Fin.castAddEmb 1).trans σ.toEmbedding
  obtain ⟨ψ, hψ_ne, hψ_fix, hψ_eq⟩ := restrictEmbedMap emb hφ (fun i ↦ hfix (emb i))
  obtain ⟨f, hf_ne, hf_std⟩ :=
    (isStandardTwoMap_iff ψ).mp (isStandardTwoMap_of_fix_stdProj hψ_ne (hψ_fix 0) (hψ_fix 1))
  exact ⟨f, hf_ne, fun hp0 hp1 z ↦ by rw [← hψ_eq, hf_std, stdTwoMap_rankOneTwoProj]⟩

private lemma exists_unitPhase (c : ℂ) : ∃ u : Circle, (u : ℂ) * (‖c‖ : ℂ) = c := by
  by_cases h : c = 0
  · exact ⟨1, by simp [h]⟩
  · exact ⟨⟨c / ‖c‖, mem_sphere_zero_iff_norm.mpr (by simp [h])⟩,
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))⟩

private def Fin3BlockForm (P : PureState (EuclideanSpace ℂ (Fin 3)))
    (r₁ r₂ r₃ : ℝ) (z₁₂ z₁₃ z₂₃ : Circle) : Prop :=
  pureStateMatrix P 0 0 = ((r₁ ^ 2 : ℝ) : ℂ) ∧ pureStateMatrix P 1 1 = ((r₂ ^ 2 : ℝ) : ℂ) ∧
  pureStateMatrix P 2 2 = ((r₃ ^ 2 : ℝ) : ℂ) ∧
  pureStateMatrix P 0 1 = (z₁₂ : ℂ) * (r₁ : ℂ) * (r₂ : ℂ) ∧
  pureStateMatrix P 0 2 = (z₁₃ : ℂ) * (r₁ : ℂ) * (r₃ : ℂ) ∧
  pureStateMatrix P 1 2 = (z₂₃ : ℂ) * (r₂ : ℂ) * (r₃ : ℂ)

private lemma three_pureState_canonical (P : PureState (EuclideanSpace ℂ (Fin 3))) :
    ∃ (r₁ r₂ r₃ : ℝ), 0 ≤ r₁ ∧ 0 ≤ r₂ ∧ 0 ≤ r₃ ∧ ∃ z w : Circle,
      Fin3BlockForm P r₁ r₂ r₃ z w (z⁻¹ * w) := by
  rcases exists_pureStateVec P with ⟨v, hv, rfl⟩
  rcases exists_unitPhase (v.ofLp 0) with ⟨u₀, hu₀⟩
  rcases exists_unitPhase (v.ofLp 1) with ⟨u₁, hu₁⟩
  rcases exists_unitPhase (v.ofLp 2) with ⟨u₂, hu₂⟩
  have hprod : ∀ (a b : Circle) (r s : ℝ),
      ((a : ℂ) * (r : ℂ)) * conj ((b : ℂ) * (s : ℂ)) =
        ((a * b⁻¹ : Circle) : ℂ) * (r : ℂ) * (s : ℂ) := fun a b r s ↦ by
    rw [map_mul, Complex.conj_ofReal, ← Circle.coe_inv_eq_conj, Circle.coe_mul]; ring
  refine ⟨‖v.ofLp 0‖, ‖v.ofLp 1‖, ‖v.ofLp 2‖, norm_nonneg _, norm_nonneg _, norm_nonneg _,
    u₀ * u₁⁻¹, u₀ * u₂⁻¹, ?_⟩
  simp only [Fin3BlockForm, pureStateMatrix_pureStateVec]
  refine ⟨by rw [Complex.mul_conj', ← Complex.ofReal_pow],
    by rw [Complex.mul_conj', ← Complex.ofReal_pow],
    by rw [Complex.mul_conj', ← Complex.ofReal_pow],
    by conv_lhs => rw [← hu₀, ← hu₁]; exact hprod u₀ u₁ _ _,
    by conv_lhs => rw [← hu₀, ← hu₂]; exact hprod u₀ u₂ _ _,
    by rw [show (u₀ * u₁⁻¹)⁻¹ * (u₀ * u₂⁻¹) = u₁ * u₂⁻¹ by group]
       conv_lhs => rw [← hu₁, ← hu₂]; exact hprod u₁ u₂ _ _⟩

private lemma pureStateMatrix_mul_eq {n : ℕ} (Q : PureState (EuclideanSpace ℂ (Fin n)))
    (a b c d : Fin n) :
    pureStateMatrix Q a b * pureStateMatrix Q c d =
      pureStateMatrix Q a d * pureStateMatrix Q c b := by
  rcases exists_pureStateVec Q with ⟨y, hy, rfl⟩; simp only [pureStateMatrix_pureStateVec]; ring

private lemma prop_finite_dim_diagonal_three
    {φ : PureState (EuclideanSpace ℂ (Fin 3)) → PureState (EuclideanSpace ℂ (Fin 3))}
    (hφ : IsNonexpansive φ) (hfix : ∀ j : Fin 3, φ (stdProj 3 j) = stdProj 3 j) :
    ∃ d : Fin 3 → Circle, d 0 = 1 ∧ DiagCircleCases φ d := by
  let σ₁₂ : Fin (2 + 1) ≃ Fin 3 := Equiv.refl (Fin 3)
  let σ₁₃ : Fin (2 + 1) ≃ Fin 3 := Equiv.swap 1 2
  let σ₂₃ : Fin (2 + 1) ≃ Fin 3 := (Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap (0 : Fin 3) 1)
  obtain ⟨f₁₂, _, hf₁₂⟩ := getBlockCircleMap hφ hfix σ₁₂
  obtain ⟨f₁₃, _, hf₁₃⟩ := getBlockCircleMap hφ hfix σ₁₃
  obtain ⟨f₂₃, hf₂₃_ne, hf₂₃⟩ := getBlockCircleMap hφ hfix σ₂₃
  have hblocks : ∀ P {r₁ r₂ r₃ : ℝ}, 0 ≤ r₁ → 0 ≤ r₂ → 0 ≤ r₃ → ∀ z w : Circle,
      Fin3BlockForm P r₁ r₂ r₃ z w (z⁻¹ * w) →
      Fin3BlockForm (φ P) r₁ r₂ r₃ (f₁₂ z) (f₁₃ w) (f₂₃ (z⁻¹ * w)) := by
    rintro P r₁ r₂ r₃ h₁ h₂ h₃ z w ⟨h00, h11, h22, h01, h02, h12⟩
    have b₁₂ := three_block_entry_of_perm hφ hfix σ₁₂ f₁₂ hf₁₂ P h₁ h₂ z h00 h11 h22 h01
    have b₁₃ := three_block_entry_of_perm hφ hfix σ₁₃ f₁₃ hf₁₃ P h₁ h₃ w h00 h22 h11 h02
    have b₂₃ := three_block_entry_of_perm hφ hfix σ₂₃ f₂₃ hf₂₃ P h₂ h₃ (z⁻¹ * w) h11 h22 h00 h12
    exact ⟨b₁₂.1, b₁₂.2.1, b₁₂.2.2.1, b₁₂.2.2.2, b₁₃.2.2.2, b₂₃.2.2.2⟩
  have hcocycle : ∀ z w : Circle, f₁₂ z * f₂₃ (z⁻¹ * w) = f₁₃ w := fun z w ↦ by
    let r : ℝ := 1 / √3; have hr_pos : 0 < r := by dsimp [r]; positivity
    let v : EuclideanSpace ℂ (Fin 3) :=
      WithLp.toLp 2 ![(r : ℂ), conj (z : ℂ) * (r : ℂ), conj (w : ℂ) * (r : ℂ)]
    have hv0 : v.ofLp 0 = (r : ℂ) := rfl; have hv1 : v.ofLp 1 = conj (z : ℂ) * (r : ℂ) := rfl
    have hv2 : v.ofLp 2 = conj (w : ℂ) * (r : ℂ) := rfl
    have hv : ‖v‖ = 1 := by
      have hsq : ‖v‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [hv0, hv1, hv2, norm_mul, Complex.norm_conj, Circle.norm_coe, one_mul,
          Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
        dsimp [r]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; ring
      nlinarith [norm_nonneg v]
    have hdiag : ∀ u : Circle,
        conj (u : ℂ) * (r : ℂ) * ((u : ℂ) * (r : ℂ)) = ((r ^ 2 : ℝ) : ℂ) := fun u ↦ by
      rw [show conj (u : ℂ) * (r : ℂ) * ((u : ℂ) * (r : ℂ)) =
        ((u : ℂ) * conj (u : ℂ)) * (r : ℂ) ^ 2 by ring, circle_mul_conj, one_mul]; push_cast; ring
    have hP := hblocks (pureStateVec v hv) hr_pos.le hr_pos.le hr_pos.le z w
      ⟨by simp [pureStateMatrix_pureStateVec, hv0]; ring,
      by simpa [pureStateMatrix_pureStateVec, hv1] using hdiag z,
      by simpa [pureStateMatrix_pureStateVec, hv2] using hdiag w,
      by simp [pureStateMatrix_pureStateVec, hv0, hv1]; ring,
      by simp [pureStateMatrix_pureStateVec, hv0, hv2]; ring,
      by rw [pureStateMatrix_pureStateVec, hv1, hv2, map_mul, Complex.conj_conj,
        Complex.conj_ofReal, Circle.coe_mul, Circle.coe_inv_eq_conj]; ring⟩
    have hmul := pureStateMatrix_mul_eq (φ (pureStateVec v hv)) 0 1 1 2
    rw [hP.2.2.2.1, hP.2.2.2.2.2, hP.2.1, hP.2.2.2.2.1] at hmul
    exact Circle.coe_injective (mul_right_cancel₀
      (pow_ne_zero 4 (Complex.ofReal_ne_zero.mpr hr_pos.ne'))
      (by rw [Circle.coe_mul]; push_cast at hmul ⊢; linear_combination hmul))
  have hf₁₃_eq : ∀ w : Circle, f₁₃ w = f₁₂ 1 * f₂₃ w := fun w ↦ by simpa using (hcocycle 1 w).symm
  have hf₁₂_eq : ∀ z : Circle, f₁₂ z = f₁₃ 1 * (f₂₃ z⁻¹)⁻¹ := fun z ↦
    eq_mul_inv_of_mul_eq (by simpa using hcocycle z 1)
  let c : Circle := (f₁₃ 1)⁻¹ * f₁₂ 1; let g : Circle → Circle := fun z ↦ c * f₂₃ z
  have hg_ne : IsNonexpansive g := (isNonexpansive_iff g).mpr fun x y ↦ by
    have hd : dist (c * f₂₃ x) (c * f₂₃ y) = dist (f₂₃ x) (f₂₃ y) := by
      change dist ((c * f₂₃ x : Circle) : ℂ) ((c * f₂₃ y : Circle) : ℂ) = dist (f₂₃ x : ℂ) _
      rw [dist_eq_norm, dist_eq_norm, Circle.coe_mul c, Circle.coe_mul c, ← mul_sub, norm_mul,
        Circle.norm_coe, one_mul]
    exact hd.trans_le ((isNonexpansive_iff f₂₃).mp hf₂₃_ne x y)
  have hg_mul : ∀ u v : Circle, g (u * v) = g u * g v := fun u v ↦ by
    have h := hcocycle u⁻¹ v; rw [inv_inv, hf₁₂_eq u⁻¹, hf₁₃_eq v, inv_inv] at h
    have h' : f₂₃ (u * v) = c * f₂₃ u * f₂₃ v := by
      rw [show f₂₃ (u * v) = (f₁₃ 1 * (f₂₃ u)⁻¹)⁻¹ * ((f₁₃ 1 * (f₂₃ u)⁻¹) * f₂₃ (u * v)) by group,
        h, mul_inv, inv_inv]; dsimp [c]; ac_rfl
    dsimp [g]; rw [h']; ac_rfl
  let d : Fin 3 → Circle := ![1, (f₁₂ 1)⁻¹, (f₁₃ 1)⁻¹]
  have hd01 : (d 0 : ℂ) * conj (d 1 : ℂ) = (f₁₂ 1 : ℂ) := by simp [d, ← Circle.coe_inv_eq_conj]
  have hd02 : (d 0 : ℂ) * conj (d 2 : ℂ) = (f₁₃ 1 : ℂ) := by simp [d, ← Circle.coe_inv_eq_conj]
  have hd12 : (d 1 : ℂ) * conj (d 2 : ℂ) = ((c⁻¹ : Circle) : ℂ) := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul,
      show d 1 * (d 2)⁻¹ = c⁻¹ by dsimp [d, c]; rw [mul_inv, inv_inv, mul_comm]]
  have finish : ∀ (k : Circle → Circle)
      (ψ : PureState (EuclideanSpace ℂ (Fin 3)) → PureState (EuclideanSpace ℂ (Fin 3))),
      (∀ u, f₂₃ u = c⁻¹ * k u) → (∀ u, (k u⁻¹)⁻¹ = k u) →
      (∀ P {r₁ r₂ r₃ : ℝ}, 0 ≤ r₁ → 0 ≤ r₂ → 0 ≤ r₃ → ∀ z w : Circle,
        Fin3BlockForm P r₁ r₂ r₃ z w (z⁻¹ * w) →
        Fin3BlockForm (ψ P) r₁ r₂ r₃ (k z) (k w) (k (z⁻¹ * w))) →
      ∀ P, φ P = unitaryConjPureState (diagLIE d) (ψ P) := fun k ψ hf23 hk_inv hψ_mat P ↦ by
    rcases three_pureState_canonical P with ⟨r₁, r₂, r₃, h₁, h₂, h₃, z, w, hform⟩
    have hP := hblocks P h₁ h₂ h₃ z w hform; have hQ := hψ_mat P h₁ h₂ h₃ z w hform
    have hf13 : ∀ u : Circle, f₁₃ u = f₁₃ 1 * k u := fun u ↦ by rw [hf₁₃_eq, hf23]; dsimp [c]; group
    have hf12 : ∀ u : Circle, f₁₂ u = f₁₂ 1 * k u := fun u ↦ by
      rw [hf₁₂_eq, hf23, mul_inv, inv_inv, hk_inv]; dsimp [c]
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
    refine pureStateMatrix_fin3_eq_of_upper ?_ ?_ ?_ ?_ ?_ ?_ <;>
      rw [pureStateMatrix_unitaryConj_diagUnitary]
    · rw [hP.1, hQ.1, mul_right_comm, circle_mul_conj, one_mul]
    · rw [hP.2.1, hQ.2.1, mul_right_comm, circle_mul_conj, one_mul]
    · rw [hP.2.2.1, hQ.2.2.1, mul_right_comm, circle_mul_conj, one_mul]
    · rw [hP.2.2.2.1, hQ.2.2.2.1, hf12 z, Circle.coe_mul, ← hd01]; ring
    · rw [hP.2.2.2.2.1, hQ.2.2.2.2.1, hf13 w, Circle.coe_mul, ← hd02]; ring
    · rw [hP.2.2.2.2.2, hQ.2.2.2.2.2, hf23 (z⁻¹ * w), Circle.coe_mul, ← hd12]; ring
  refine ⟨d, rfl, ?_⟩
  rcases isNonexpansive_circle_hom_cases hg_ne hg_mul with h_id | h_inv | h_one
  · exact Or.inl (finish id id (fun u ↦ eq_inv_mul_of_mul_eq (h_id u)) (fun _ ↦ inv_inv _)
      fun _ _ _ _ _ _ _ _ _ h ↦ h)
  · refine Or.inr (Or.inl (finish (·⁻¹) transposePureState
      (fun u ↦ eq_inv_mul_of_mul_eq (h_inv u)) (fun _ ↦ inv_inv _)
      fun P _ _ _ _ _ _ z w ⟨h00, h11, h22, h01, h02, h12⟩ ↦ ?_))
    have htr : ∀ a b : Fin 3,
        pureStateMatrix (transposePureState P) a b = conj (pureStateMatrix P a b) := fun a b ↦ by
      rw [pureStateMatrix_transposePureState, Matrix.transpose_apply,
        ← (pureStateMatrix_isHermitian P).apply b a]; rfl
    refine ⟨by rw [htr, h00, Complex.conj_ofReal], by rw [htr, h11, Complex.conj_ofReal],
      by rw [htr, h22, Complex.conj_ofReal], ?_, ?_, ?_⟩ <;>
      simp only [htr, h01, h02, h12, map_mul, Complex.conj_ofReal, ← Circle.coe_inv_eq_conj]
  · refine Or.inr (Or.inr (finish (fun _ ↦ 1) (entryAbsMap 3)
      (fun u ↦ eq_inv_mul_of_mul_eq (h_one u)) (fun _ ↦ inv_one)
      fun P r₁ r₂ r₃ h₁ h₂ h₃ z w ⟨h00, h11, h22, h01, h02, h12⟩ ↦ ?_))
    have hn_mul : ∀ (u : Circle) (a b : ℝ), 0 ≤ a → 0 ≤ b →
        (‖(u : ℂ) * (a : ℂ) * (b : ℂ)‖ : ℂ) = (a : ℂ) * (b : ℂ) := fun u a b ha hb ↦ by
      rw [norm_mul, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, Complex.ofReal_mul]
    simp only [Fin3BlockForm, pureStateMatrix_entryAbsMap, Circle.coe_one, one_mul]
    exact ⟨by rw [h00, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)],
      by rw [h11, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)],
      by rw [h22, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)],
      by rw [h01, hn_mul z r₁ r₂ h₁ h₂], by rw [h02, hn_mul w r₁ r₃ h₁ h₃],
      by rw [h12, hn_mul (z⁻¹ * w) r₂ r₃ h₂ h₃]⟩

end BaseCaseDimThree

/-! ### Inductive Step (`n = m + 1`, `3 ≤ m`) -/

section InductiveStep

private lemma conj_diag_inv_cancel {n : ℕ} (d : Fin n → Circle)
    (P : PureState (EuclideanSpace ℂ (Fin n))) :
    unitaryConjPureState (diagLIE d) (unitaryConjPureState (diagLIE d⁻¹) P) = P := by
  rw [unitaryConjPureState_mul, diagUnitary_mul, mul_inv_cancel, diagUnitary_one, map_one,
    unitaryConjPureState_one]

private lemma conj_inv_diag_cancel {n : ℕ} (d : Fin n → Circle)
    (P : PureState (EuclideanSpace ℂ (Fin n))) :
    unitaryConjPureState (diagLIE d⁻¹) (unitaryConjPureState (diagLIE d) P) = P := by
  simpa using conj_diag_inv_cancel d⁻¹ P

private noncomputable def topOrAbs (isAbs : Bool) (k : ℕ) :
    PureState (EuclideanSpace ℂ (Fin k)) → PureState (EuclideanSpace ℂ (Fin k)) :=
  fun P ↦ if isAbs then entryAbsMap k P else P

private lemma continuous_topOrAbs (isAbs : Bool) (k : ℕ) : Continuous (topOrAbs isAbs k) := by
  cases isAbs <;> [exact continuous_id; exact (isNonexpansive_entryAbsMap k).continuous]

private lemma embedPureState_topOrAbs (isAbs : Bool) {k n : ℕ} (f : Fin k ↪ Fin n)
    (P : PureState (EuclideanSpace ℂ (Fin k))) :
    topOrAbs isAbs n (embedPureState f P) = embedPureState f (topOrAbs isAbs k P) := by
  cases isAbs <;> [rfl; exact embedPureState_entryAbsMap f P]

private lemma mul_pureStateMatrix_topOrAbs (isAbs : Bool) {k r : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {P : PureState (EuclideanSpace ℂ (Fin k))} {Q : PureState (EuclideanSpace ℂ (Fin r))}
    {a b : Fin k} {i j : Fin r}
    (h : pureStateMatrix P a b = (c : ℂ) * pureStateMatrix Q i j) :
    pureStateMatrix (topOrAbs isAbs k P) a b =
      (c : ℂ) * pureStateMatrix (topOrAbs isAbs r Q) i j := by
  cases isAbs
  · simpa [topOrAbs] using h
  · simp only [topOrAbs, ↓reduceIte, pureStateMatrix_entryAbsMap, h, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hc, Complex.ofReal_mul]

private lemma dist_pureStateVec_le_two_norm_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {u v : H} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    dist (pureStateVec u hu) (pureStateVec v hv) ≤ 2 * ‖u - v‖ := by
  rw [Subtype.dist_eq, dist_eq_norm, coe_pureStateVec, coe_pureStateVec]
  refine opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hdiff : (rankOne ℂ u u - rankOne ℂ v v) x = ⟪u - v, x⟫_ℂ • u + ⟪v, x⟫_ℂ • (u - v) := by
    simp only [sub_apply, rankOne_apply, inner_sub_left, sub_smul, smul_sub]; abel
  calc ‖(rankOne ℂ u u - rankOne ℂ v v) x‖
      ≤ ‖⟪u - v, x⟫_ℂ • u‖ + ‖⟪v, x⟫_ℂ • (u - v)‖ := by rw [hdiff]; exact norm_add_le _ _
    _ ≤ ‖u - v‖ * ‖x‖ + 1 * ‖x‖ * ‖u - v‖ := by
        rw [norm_smul, norm_smul, hu, mul_one]; gcongr
        · exact norm_inner_le_norm (𝕜 := ℂ) (u - v) x
        · simpa [hv] using norm_inner_le_norm (𝕜 := ℂ) v x
    _ = 2 * ‖u - v‖ * ‖x‖ := by ring

private lemma pureState_eq_of_eq_on_entry_one_ne_zero {m : ℕ} (hm : 3 ≤ m)
    {f g : PureState (EuclideanSpace ℂ (Fin (m + 1))) →
      PureState (EuclideanSpace ℂ (Fin (m + 1)))}
    (hf : Continuous f) (hg : Continuous g)
    (heq : ∀ P : PureState (EuclideanSpace ℂ (Fin (m + 1))),
      pureStateMatrix P ⟨1, by omega⟩ ⟨1, by omega⟩ ≠ 0 → f P = g P)
    (P : PureState (EuclideanSpace ℂ (Fin (m + 1)))) : f P = g P := by
  let i₁ : Fin (m + 1) := ⟨1, by omega⟩
  by_cases h11 : pureStateMatrix P i₁ i₁ ≠ 0
  · exact heq P h11
  · push Not at h11; rcases exists_pureStateVec P with ⟨v, hv, rfl⟩
    let c : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have hc_pos : ∀ k, 0 < c k := fun k ↦ by dsimp [c]; positivity
    let w : ℕ → EuclideanSpace ℂ (Fin (m + 1)) :=
      fun k ↦ v + (c k : ℂ) • EuclideanSpace.single i₁ (1 : ℂ)
    have hv1 : v.ofLp i₁ = 0 := by
      rw [pureStateMatrix_pureStateVec, Complex.mul_conj', ← Complex.ofReal_pow] at h11
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (v.ofLp i₁), Complex.ofReal_eq_zero.mp h11])
    have hw1 : ∀ k, (w k).ofLp i₁ = (c k : ℂ) := fun k ↦ by
      simp [w, PiLp.add_apply, PiLp.smul_apply, hv1]
    have hw_ne : ∀ k, w k ≠ 0 := fun k hk ↦ (Complex.ofReal_ne_zero.mpr (hc_pos k).ne') <| by
      simpa [hw1 k] using congrArg (fun x : EuclideanSpace ℂ (Fin (m + 1)) ↦ x.ofLp i₁) hk
    have norm_inv_w : ∀ k, ‖((‖w k‖⁻¹ : ℝ) : ℂ) • w k‖ = 1 := fun k ↦ by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hw_ne k))]
    let u : ℕ → EuclideanSpace ℂ (Fin (m + 1)) := fun k ↦ ((‖w k‖⁻¹ : ℝ) : ℂ) • w k
    have hc0 : Filter.Tendsto (fun k ↦ (c k : ℂ)) Filter.atTop (nhds 0) := by
      rw [← Complex.ofReal_zero]
      exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
        tendsto_one_div_add_atTop_nhds_zero_nat).congr fun k ↦ by simp [c]
    have hw_tend : Filter.Tendsto w Filter.atTop (nhds v) := by
      simpa [w] using (tendsto_const_nhds (x := v)).add
        (hc0.smul (tendsto_const_nhds (x := EuclideanSpace.single i₁ (1 : ℂ))))
    have hu_tend : Filter.Tendsto u Filter.atTop (nhds v) := by
      have hnorm := continuous_norm.continuousAt.tendsto.comp hw_tend; rw [hv] at hnorm
      have hinv := Complex.continuous_ofReal.continuousAt.tendsto.comp (hnorm.inv₀ one_ne_zero)
      rw [inv_one, Complex.ofReal_one] at hinv; simpa [u] using hinv.smul hw_tend
    have hP_tend : Filter.Tendsto (fun k ↦ pureStateVec (u k) (norm_inv_w k)) Filter.atTop
        (nhds (pureStateVec v hv)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ ↦ dist_nonneg)
        (fun k ↦ dist_pureStateVec_le_two_norm_sub (norm_inv_w k) hv) ?_
      simpa [u] using (tendsto_const_nhds (x := (2 : ℝ))).mul
        (tendsto_iff_norm_sub_tendsto_zero.mp hu_tend)
    refine tendsto_nhds_unique (hf.continuousAt.tendsto.comp hP_tend)
      ((hg.continuousAt.tendsto.comp hP_tend).congr fun k ↦ (heq _ ?_).symm)
    rw [pureStateMatrix_pureStateVec, Complex.mul_conj']; dsimp [u]; rw [hw1 k]
    exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (hw_ne k))))
      (Complex.ofReal_ne_zero.mpr (hc_pos k).ne'))))

private lemma fin1_eq_stdProj (R : PureState (EuclideanSpace ℂ (Fin 1))) : R = stdProj 1 0 := by
  apply pureStateMatrix_injective; ext i j; fin_cases i; fin_cases j
  rw [pureStateMatrix_stdProj]; simpa [Matrix.trace] using pureStateMatrix_trace R

private lemma prop_finite_dim_diagonal_succ_normalized {m : ℕ} (hm : 3 ≤ m)
    (ih : ∀ {ψ : PureState (EuclideanSpace ℂ (Fin m)) → PureState (EuclideanSpace ℂ (Fin m))},
      IsNonexpansive ψ → (∀ j : Fin m, ψ (stdProj m j) = stdProj m j) →
      ∃ d : Fin m → Circle, d ⟨0, by omega⟩ = 1 ∧ DiagCircleCases ψ d)
    (isAbs : Bool)
    {ψ : PureState (EuclideanSpace ℂ (Fin (m + 1))) → PureState (EuclideanSpace ℂ (Fin (m + 1)))}
    (hψ : IsNonexpansive ψ) (hfix : ∀ j : Fin (m + 1), ψ (stdProj (m + 1) j) = stdProj (m + 1) j)
    (h_top : ∀ P : PureState (EuclideanSpace ℂ (Fin m)),
      ψ (blockTopPureState m 1 P) = blockTopPureState m 1 (topOrAbs isAbs m P)) :
    ∃ d : Fin (m + 1) → Circle, d 0 = 1 ∧
      ∀ P : PureState (EuclideanSpace ℂ (Fin (m + 1))),
        ψ P = unitaryConjPureState (diagLIE d) (topOrAbs isAbs (m + 1) P) := by
  have : NeZero m := ⟨by omega⟩; have : NeZero (m - 1) := ⟨by omega⟩
  obtain ⟨ψ_bot, hψ_bot_ne, hψ_bot_fix, hψ_bot_eq⟩ :=
    restrictEmbedMap (Fin.succEmb m) hψ (fun i ↦ hfix (Fin.succ i))
  obtain ⟨d_bot, hd_bot0, hd_bot_cases⟩ := ih hψ_bot_ne hψ_bot_fix
  let f_top : Fin (m - 1) ↪ Fin m := ⟨fun i ↦ ⟨i.1 + 1, by have := i.isLt; omega⟩,
    fun i j h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  let f_bot : Fin (m - 1) ↪ Fin m := ⟨fun i ↦ ⟨i.1, by have := i.isLt; omega⟩,
    fun i j h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have hf_overlap : f_top.trans (Fin.castAddEmb 1) = f_bot.trans (Fin.succEmb m) := by ext; rfl
  have hoverlap_entry : ∀ (Q : PureState (EuclideanSpace ℂ (Fin (m - 1)))) (a b : Fin (m - 1)),
      pureStateMatrix (ψ_bot (embedPureState f_bot Q)) (f_bot a) (f_bot b) =
        pureStateMatrix (topOrAbs isAbs (m - 1) Q) a b := fun Q a b ↦ by
    have hL : embedPureState (Fin.succEmb m) (ψ_bot (embedPureState f_bot Q)) =
        embedPureState (Fin.castAddEmb 1) (topOrAbs isAbs m (embedPureState f_top Q)) := by
      rw [hψ_bot_eq, ← embedPureState_trans f_bot (Fin.succEmb m), ← hf_overlap,
        embedPureState_trans f_top (Fin.castAddEmb 1), embedPureState_castAddEmb, h_top,
        ← embedPureState_castAddEmb]
    have hM := congrArg (fun R ↦ pureStateMatrix R ((Fin.succEmb m) (f_bot a))
      ((Fin.succEmb m) (f_bot b))) hL
    have hfa : (Fin.succEmb m) (f_bot a) = (Fin.castAddEmb 1) (f_top a) :=
      (DFunLike.congr_fun hf_overlap a).symm
    have hfb : (Fin.succEmb m) (f_bot b) = (Fin.castAddEmb 1) (f_top b) :=
      (DFunLike.congr_fun hf_overlap b).symm
    rwa [pureStateMatrix_embedPureState_apply (Fin.succEmb m), hfa, hfb,
      pureStateMatrix_embedPureState_apply (Fin.castAddEmb 1), embedPureState_topOrAbs,
      pureStateMatrix_embedPureState_apply f_top] at hM
  have hd_bot_prefix : ∀ j : Fin (m - 1), d_bot (f_bot j) = 1 := fun j ↦ by
    by_cases hj : j = 0
    · subst hj; exact hd_bot0
    · have hne : (0 : Fin (m - 1)) ≠ j := fun h ↦ hj h.symm
      let Q := twoState hne 1
      have hQ0j : pureStateMatrix Q 0 j = (1 / 2 : ℂ) := by
        simpa [Q] using pureStateMatrix_twoState_apply hne 1
      have h1 := hoverlap_entry Q 0 j
      rw [show topOrAbs isAbs (m - 1) Q = Q by
        cases isAbs <;> [rfl; exact twoState_one_entryAbs hne], hQ0j] at h1
      have hR : pureStateMatrix (ψ_bot (embedPureState f_bot Q)) (f_bot 0) (f_bot j) =
          (d_bot (f_bot 0) : ℂ) * (1 / 2 : ℂ) * conj (d_bot (f_bot j) : ℂ) := by
        rcases hd_bot_cases with h | h | h <;> rw [h, pureStateMatrix_unitaryConj_diagUnitary]
        · rw [pureStateMatrix_embedPureState_apply, hQ0j]
        · rw [embedPureState_transposePureState, twoState_one_transpose,
            pureStateMatrix_embedPureState_apply, hQ0j]
        · rw [embedPureState_entryAbsMap, twoState_one_entryAbs,
            pureStateMatrix_embedPureState_apply, hQ0j]
      rw [hR, show f_bot 0 = ⟨0, by omega⟩ from Fin.ext rfl, hd_bot0, Circle.coe_one,
        one_mul] at h1
      exact Circle.coe_injective ((starRingEnd ℂ).injective (by
        simpa using mul_left_cancel₀ (by norm_num : (1 / 2 : ℂ) ≠ 0) (h1.trans (mul_one _).symm)))
  have hψ_bot_exact : ∀ P : PureState (EuclideanSpace ℂ (Fin m)),
      ψ_bot P = unitaryConjPureState (diagLIE d_bot) (topOrAbs isAbs m P) := by
    let i₀ : Fin (m - 1) := ⟨0, by omega⟩; let i₁ : Fin (m - 1) := ⟨1, by omega⟩
    have hi : i₀ ≠ i₁ := by intro h; simp [i₀, i₁] at h
    let circleI : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
    obtain ⟨hQI, hQI_t, hQI_abs⟩ := pureStateMatrix_twoState_circleI hi
    have hover := hoverlap_entry (twoState hi circleI) i₀ i₁
    have hd01 : d_bot (f_bot i₀) = 1 ∧ d_bot (f_bot i₁) = 1 :=
      ⟨hd_bot_prefix i₀, hd_bot_prefix i₁⟩
    cases isAbs <;> rcases hd_bot_cases with h | h | h <;> first | exact h | exfalso
    all_goals
      rw [h, pureStateMatrix_unitaryConj_diagUnitary] at hover
      try rw [embedPureState_transposePureState] at hover
      try rw [embedPureState_entryAbsMap] at hover
      rw [pureStateMatrix_embedPureState_apply, hd01.1, hd01.2] at hover
      simp only [Circle.coe_one, one_mul, mul_one, map_one, topOrAbs, ite_true, ite_false,
        Bool.false_eq_true] at hover
      try rw [hQI_t] at hover
      try rw [hQI_abs] at hover
      try rw [hQI] at hover
    · have := congrArg Complex.im hover; simp at this; linarith
    all_goals (have := congrArg Complex.re hover; simp at this)
  let c : Circle := d_bot ⟨m - 1, by omega⟩
  let d_corr : Fin (m + 1) → Circle := fun i ↦ if i.1 = m then c⁻¹ else 1
  have hd_corr0 : d_corr 0 = 1 := by simp [d_corr, show (0 : ℕ) ≠ m by omega]
  have hd_corr_top : d_corr ∘ ⇑(Fin.castAddEmb 1) = 1 := by ext i; simp [d_corr, i.isLt.ne]
  have hd_corr_bot : (d_corr ∘ ⇑(Fin.succEmb m)) * d_bot = 1 := by
    funext i; have hi_lt := i.isLt; change d_corr (Fin.succ i) * d_bot i = 1
    simp only [d_corr, Fin.val_succ]; split_ifs with h
    · rw [show i = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp; omega)]; simp [c]
    · rw [show i = f_bot ⟨i.1, by omega⟩ from Fin.ext rfl, hd_bot_prefix ⟨i.1, by omega⟩, one_mul]
  let ψ' := fun P ↦ unitaryConjPureState (diagLIE d_corr) (ψ P)
  have hψ'_ne : IsNonexpansive ψ' :=
    (Isometry.isNonexpansive (isometry_unitaryConjPureState _)).comp hψ
  have hψ'_top : ∀ P : PureState (EuclideanSpace ℂ (Fin m)),
      ψ' (blockTopPureState m 1 P) = blockTopPureState m 1 (topOrAbs isAbs m P) := fun P ↦ by
    dsimp [ψ']; rw [h_top P, ← embedPureState_castAddEmb, embedPureState_unitaryConj_diagUnitary,
      hd_corr_top, diagUnitary_one, map_one, unitaryConjPureState_one, embedPureState_castAddEmb]
  have hψ'_bot : ∀ P : PureState (EuclideanSpace ℂ (Fin m)),
      ψ' (embedPureState (Fin.succEmb m) P) =
        embedPureState (Fin.succEmb m) (topOrAbs isAbs m P) := fun P ↦ by
    dsimp [ψ']; rw [← hψ_bot_eq, hψ_bot_exact, embedPureState_unitaryConj_diagUnitary,
      unitaryConjPureState_mul, diagUnitary_mul, hd_corr_bot, diagUnitary_one, map_one,
      unitaryConjPureState_one]
  have hψ'_fix : ∀ j : Fin (m + 1), ψ' (stdProj (m + 1) j) = stdProj (m + 1) j := fun j ↦ by
    simp [ψ', hfix j]
  have hψ'_on_ne : ∀ P : PureState (EuclideanSpace ℂ (Fin (m + 1))),
      pureStateMatrix P ⟨1, by omega⟩ ⟨1, by omega⟩ ≠ 0 → ψ' P = topOrAbs isAbs (m + 1) P := by
    intro P hP11
    obtain ⟨lam₁, hlam₁0, _, P₁, P₂, htop_P, hbot_P⟩ :=
      block_decomp_pureStateMatrix (by omega : 0 < m) (by norm_num : 0 < 1) P
    have hrem1 := remark_additional_block_nonexpansive hψ'_ne htop_P hbot_P (hψ'_top P₁) (by
      rw [fin1_eq_stdProj P₂, ← embedPureState_natAddEmb, embedPureState_stdProj, hψ'_fix])
    let σ : Fin (1 + m) ≃ Fin (m + 1) := finCongr (Nat.add_comm 1 m)
    let W := permEquiv σ
    let ψ'' := unitaryConjPureState W.symm ∘ ψ' ∘ unitaryConjPureState W
    have hψ''_ne : IsNonexpansive ψ'' :=
      (Isometry.isNonexpansive (isometry_unitaryConjPureState W.symm)).comp
        (hψ'_ne.comp (Isometry.isNonexpansive (isometry_unitaryConjPureState W)))
    let P'' := unitaryConjPureState W.symm P
    obtain ⟨lam₂, _, hlam₂1, Q₁, Q₂, htop_P'', hbot_P''⟩ :=
      block_decomp_pureStateMatrix (by norm_num : 0 < 1) (by omega : 0 < m) P''
    have hrem2 := remark_additional_block_nonexpansive hψ''_ne htop_P'' hbot_P''
      ((isometry_unitaryConjPureState W).injective (by
        simp only [ψ'', Function.comp_apply, W, unitaryConj_permEquiv_symm_self,
          unitaryConj_permEquiv_blockTop, fin1_eq_stdProj Q₁, embedPureState_stdProj, hψ'_fix]) :
        ψ'' (blockTopPureState 1 m Q₁) = blockTopPureState 1 m Q₁)
      ((isometry_unitaryConjPureState W).injective (by
        simp only [ψ'', Function.comp_apply, W, unitaryConj_permEquiv_symm_self,
          unitaryConj_permEquiv_blockBot]
        rw [show (Fin.natAddEmb 1).trans σ.toEmbedding = Fin.succEmb m by ext; simp [σ],
          hψ'_bot]) :
        ψ'' (blockBotPureState 1 m Q₂) = blockBotPureState 1 m (topOrAbs isAbs m Q₂))
    have h_topleft : ∀ i j : Fin m,
        pureStateMatrix (ψ' P) (Fin.castAdd 1 i) (Fin.castAdd 1 j) =
          pureStateMatrix (topOrAbs isAbs (m + 1) P) (Fin.castAdd 1 i) (Fin.castAdd 1 j) :=
      fun i j ↦ by rw [hrem1.1 i j, ← mul_pureStateMatrix_topOrAbs isAbs hlam₁0 (htop_P i j)]
    have h_botright : ∀ i j : Fin m,
        pureStateMatrix (ψ' P) (Fin.succ i) (Fin.succ j) =
          pureStateMatrix (topOrAbs isAbs (m + 1) P) (Fin.succ i) (Fin.succ j) := fun i j ↦ by
      have hsucc : ∀ k : Fin m, Fin.succ k = σ (Fin.natAdd 1 k) := fun k ↦ Fin.ext (by simp [σ])
      have h2 : ψ'' P'' = unitaryConjPureState W.symm (ψ' P) := by
        dsimp [ψ'', P'']; rw [unitaryConj_permEquiv_symm_self]
      conv_lhs => rw [hsucc i, hsucc j, ← pureStateMatrix_unitaryConj_permEquiv_symm σ (ψ' P),
        ← h2, hrem2.2 i j, ← Complex.ofReal_one, ← Complex.ofReal_sub]
      have hP''_eq := hbot_P'' i j
      rw [pureStateMatrix_unitaryConj_permEquiv_symm, ← hsucc i, ← hsucc j,
        ← Complex.ofReal_one, ← Complex.ofReal_sub] at hP''_eq
      exact (mul_pureStateMatrix_topOrAbs isAbs (sub_nonneg.mpr hlam₂1) hP''_eq).symm
    let i₀ : Fin (m + 1) := ⟨0, by omega⟩; let i₁ : Fin (m + 1) := ⟨1, by omega⟩
    let im : Fin (m + 1) := ⟨m, by omega⟩
    have h0m : pureStateMatrix (ψ' P) i₀ im =
        pureStateMatrix (topOrAbs isAbs (m + 1) P) i₀ im := by
      have hm1 := pureStateMatrix_mul_eq (ψ' P) i₀ im i₁ i₁
      have h01 : pureStateMatrix (ψ' P) i₀ i₁ =
          pureStateMatrix (topOrAbs isAbs (m + 1) P) i₀ i₁ := h_topleft ⟨0, by omega⟩ ⟨1, by omega⟩
      have h11 : pureStateMatrix (ψ' P) i₁ i₁ =
          pureStateMatrix (topOrAbs isAbs (m + 1) P) i₁ i₁ := h_topleft ⟨1, by omega⟩ ⟨1, by omega⟩
      have h1m : pureStateMatrix (ψ' P) i₁ im =
          pureStateMatrix (topOrAbs isAbs (m + 1) P) i₁ im := by
        rw [show i₁ = Fin.succ ⟨0, by omega⟩ from Fin.ext rfl,
          show im = Fin.succ ⟨m - 1, by omega⟩ from Fin.ext (by dsimp [im]; omega)]
        exact h_botright _ _
      rw [h01, h11, h1m, ← pureStateMatrix_mul_eq (topOrAbs isAbs (m + 1) P) i₀ im i₁ i₁] at hm1
      have hne : pureStateMatrix (topOrAbs isAbs (m + 1) P) i₁ i₁ ≠ 0 := by
        cases isAbs
        · exact hP11
        · simpa [topOrAbs, pureStateMatrix_entryAbsMap] using
            Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hP11)
      exact mul_right_cancel₀ hne hm1
    have hbot : ∀ {x y : Fin (m + 1)}, x.1 ≠ 0 → y.1 ≠ 0 →
        pureStateMatrix (ψ' P) x y = pureStateMatrix (topOrAbs isAbs (m + 1) P) x y :=
      fun {x y} hx hy ↦ by
        rw [show x = Fin.succ ⟨x.1 - 1, by have := x.isLt; omega⟩ from Fin.ext (by dsimp; omega),
          show y = Fin.succ ⟨y.1 - 1, by have := y.isLt; omega⟩ from Fin.ext (by dsimp; omega)]
        exact h_botright _ _
    apply pureStateMatrix_injective; ext a b; have ha_lt := a.isLt; have hb_lt := b.isLt
    by_cases ha : a.1 < m <;> by_cases hb : b.1 < m
    · exact h_topleft ⟨a.1, ha⟩ ⟨b.1, hb⟩
    · by_cases ha0 : a.1 = 0
      · rw [show a = i₀ from Fin.ext ha0, show b = im from Fin.ext (by dsimp [im]; omega)]
        exact h0m
      · exact hbot ha0 (by omega)
    · by_cases hb0 : b.1 = 0
      · rw [show a = im from Fin.ext (by dsimp [im]; omega), show b = i₀ from Fin.ext hb0,
          ← (pureStateMatrix_isHermitian _).apply im i₀,
          ← (pureStateMatrix_isHermitian _).apply im i₀, h0m]
      · exact hbot (by omega) hb0
    · exact hbot (by omega) (by omega)
  refine ⟨d_corr⁻¹, by simp [hd_corr0], fun P ↦ ?_⟩
  have h1 := congrArg (unitaryConjPureState (diagLIE d_corr⁻¹))
    (pureState_eq_of_eq_on_entry_one_ne_zero hm hψ'_ne.continuous
      (continuous_topOrAbs isAbs (m + 1)) hψ'_on_ne P)
  dsimp [ψ'] at h1; rwa [conj_inv_diag_cancel] at h1

private lemma prop_finite_dim_diagonal_succ {m : ℕ} (hm : 3 ≤ m)
    (ih : ∀ {ψ : PureState (EuclideanSpace ℂ (Fin m)) → PureState (EuclideanSpace ℂ (Fin m))},
      IsNonexpansive ψ → (∀ j : Fin m, ψ (stdProj m j) = stdProj m j) →
      ∃ d : Fin m → Circle, d ⟨0, by omega⟩ = 1 ∧ DiagCircleCases ψ d)
    {φ : PureState (EuclideanSpace ℂ (Fin (m + 1))) → PureState (EuclideanSpace ℂ (Fin (m + 1)))}
    (hφ : IsNonexpansive φ) (hfix : ∀ j : Fin (m + 1), φ (stdProj (m + 1) j) = stdProj (m + 1) j) :
    ∃ d : Fin (m + 1) → Circle, d 0 = 1 ∧ DiagCircleCases φ d := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨φ_top, hφ_top_ne, hφ_top_fix, hφ_top_eq⟩ :=
    restrictEmbedMap (Fin.castAddEmb 1) hφ (fun i ↦ hfix (Fin.castAdd 1 i))
  obtain ⟨d_top, hd_top0, h_top_cases⟩ := ih hφ_top_ne hφ_top_fix
  let d_pad : Fin (m + 1) → Circle := fun i ↦ if h : i.1 < m then d_top ⟨i.1, h⟩ else 1
  have hd_pad0 : d_pad 0 = 1 := by simpa [d_pad, show 0 < m by omega] using hd_top0
  have hd_pad_comp : d_pad⁻¹ ∘ ⇑(Fin.castAddEmb 1) = d_top⁻¹ := by funext i; simp [d_pad, i.isLt]
  have from_top : ∀ (isAbs : Bool)
      {χ : PureState (EuclideanSpace ℂ (Fin (m + 1))) → PureState (EuclideanSpace ℂ (Fin (m + 1)))},
      IsNonexpansive χ → (∀ j, χ (stdProj (m + 1) j) = stdProj (m + 1) j) →
      (∀ P, embedPureState (Fin.castAddEmb 1)
        (unitaryConjPureState (diagLIE d_top) (topOrAbs isAbs m P)) = χ (blockTopPureState m 1 P)) →
      ∃ d : Fin (m + 1) → Circle, d 0 = 1 ∧
        ∀ P, χ P = unitaryConjPureState (diagLIE d) (topOrAbs isAbs (m + 1) P) :=
    fun isAbs χ hχ hχ_fix hχ_top ↦ by
      let ψ := fun P ↦ unitaryConjPureState (diagLIE d_pad⁻¹) (χ P)
      obtain ⟨d', hd'0, hψ_rep⟩ := prop_finite_dim_diagonal_succ_normalized hm ih isAbs (ψ := ψ)
        ((Isometry.isNonexpansive (isometry_unitaryConjPureState _)).comp hχ)
        (fun j ↦ by simp [ψ, hχ_fix j]) (fun P ↦ by
          dsimp [ψ]; rw [← hχ_top P, embedPureState_unitaryConj_diagUnitary, hd_pad_comp,
            conj_inv_diag_cancel, embedPureState_castAddEmb])
      refine ⟨d_pad * d', by simp [hd_pad0, hd'0], fun P ↦ ?_⟩
      have h1 := congrArg (unitaryConjPureState (diagLIE d_pad)) (hψ_rep P)
      dsimp [ψ] at h1; rw [conj_diag_inv_cancel] at h1
      rw [h1, unitaryConjPureState_mul, diagUnitary_mul]
  rcases h_top_cases with h_id | h_tr | h_abs
  · obtain ⟨d, hd0, hrep⟩ := from_top false hφ hfix
      (fun P ↦ by rw [← h_id, hφ_top_eq, embedPureState_castAddEmb]; rfl)
    exact ⟨d, hd0, Or.inl hrep⟩
  · obtain ⟨d, hd0, hrep⟩ := from_top false
      (hφ.comp (Isometry.isNonexpansive (isometry_transposePureState (m + 1))))
      (fun j ↦ by simp [hfix j]) (fun P ↦ by
        simp only [Function.comp_apply, topOrAbs, Bool.false_eq_true, ↓reduceIte]
        rw [← embedPureState_castAddEmb, embedPureState_transposePureState, ← hφ_top_eq, h_tr,
          transposePureState_transposePureState])
    exact ⟨d, hd0, Or.inr (Or.inl fun P ↦ by simpa [topOrAbs] using hrep (transposePureState P))⟩
  · obtain ⟨d, hd0, hrep⟩ := from_top true hφ hfix (fun P ↦ by
      change embedPureState _ (unitaryConjPureState _ (entryAbsMap m P)) = _
      rw [← h_abs, hφ_top_eq, embedPureState_castAddEmb])
    exact ⟨d, hd0, Or.inr (Or.inr hrep)⟩

end InductiveStep

/-! ### Proposition 3.1 and Combined Uniqueness/Disjointness -/

section PropThreeOne

private lemma prop_finite_dim_diagonal_circle : ∀ (n : ℕ) (hn : 3 ≤ n),
    ∀ {φ : PureState (EuclideanSpace ℂ (Fin n)) → PureState (EuclideanSpace ℂ (Fin n))},
      IsNonexpansive φ → (∀ j : Fin n, φ (stdProj n j) = stdProj n j) →
      ∃ d : Fin n → Circle, d ⟨0, by omega⟩ = 1 ∧ DiagCircleCases φ d := by
  intro n; induction n with
  | zero => intro hn; omega
  | succ m ih =>
      intro hn φ hφ hfix; by_cases hm : 3 ≤ m
      · exact prop_finite_dim_diagonal_succ hm (fun h1 h2 ↦ ih hm h1 h2) hφ hfix
      · have hm2 : m = 2 := by omega
        subst hm2; exact prop_finite_dim_diagonal_three hφ hfix

/-- For `3 ≤ n`, every nonexpansive map `φ : P(ℂ^n) → P(ℂ^n)` fixing each standard basis
projection `stdProj n j` has the form `P ↦ U P U^*`, `P ↦ U P^t U^*`, or
`P ↦ U (entryAbsMap n P) U^*` for some diagonal unitary matrix `U` with `U_{00} = 1`. -/
theorem prop_finite_dim_diagonal {n : ℕ} (hn : 3 ≤ n)
    {φ : PureState (EuclideanSpace ℂ (Fin n)) → PureState (EuclideanSpace ℂ (Fin n))}
    (hφ : IsNonexpansive φ) (hfix : ∀ j : Fin n, φ (stdProj n j) = stdProj n j) :
    ∃ U : Matrix.unitaryGroup (Fin n) ℂ,
      (U : Matrix (Fin n) (Fin n) ℂ).IsDiag ∧
        (U : Matrix (Fin n) (Fin n) ℂ) ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 ∧
        ((∀ P, φ P = unitaryConjPureState (Matrix.UnitaryGroup.toLinearIsometryEquiv U) P) ∨
          (∀ P, φ P = unitaryConjPureState (Matrix.UnitaryGroup.toLinearIsometryEquiv U)
            (transposePureState P)) ∨
          (∀ P, φ P = unitaryConjPureState (Matrix.UnitaryGroup.toLinearIsometryEquiv U)
            (entryAbsMap n P))) := by
  obtain ⟨d, hd0, hcases⟩ := prop_finite_dim_diagonal_circle n hn hφ hfix
  exact ⟨diagUnitary d, diagUnitary_isDiag d, by simp [hd0], hcases⟩

/-- Diagonal classification for `3 ≤ n`: for any nonexpansive map `φ : P(ℂ^n) → P(ℂ^n)` fixing
every `stdProj n j`, there exists a unique diagonal unitary matrix `U` with `U_{00} = 1`
representing `φ` in exactly one of the three forms `P ↦ U P U^*`, `P ↦ U P^t U^*`, or
`P ↦ U (entryAbsMap n P) U^*`, and these three cases are mutually exclusive. -/
theorem prop_finite_dim_diagonal_unique_disjoint {n : ℕ} (hn : 3 ≤ n)
    {φ : PureState (EuclideanSpace ℂ (Fin n)) → PureState (EuclideanSpace ℂ (Fin n))}
    (hφ : IsNonexpansive φ) (hfix : ∀ j : Fin n, φ (stdProj n j) = stdProj n j) :
    ∃ U : Matrix.unitaryGroup (Fin n) ℂ,
      (U : Matrix (Fin n) (Fin n) ℂ).IsDiag ∧
        (U : Matrix (Fin n) (Fin n) ℂ) ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 ∧
      (((∀ P, φ P = unitaryConjPureState (Matrix.UnitaryGroup.toLinearIsometryEquiv U) P) ∧
        (¬ ∃ V : Matrix.unitaryGroup (Fin n) ℂ, (V : Matrix (Fin n) (Fin n) ℂ).IsDiag ∧
          ∀ P, φ P = unitaryConjPureState (Matrix.UnitaryGroup.toLinearIsometryEquiv V)
            (transposePureState P)) ∧
        (¬ ∃ V : Matrix.unitaryGroup (Fin n) ℂ, (V : Matrix (Fin n) (Fin n) ℂ).IsDiag ∧
          ∀ P, φ P = unitaryConjPureState (Matrix.UnitaryGroup.toLinearIsometryEquiv V)
            (entryAbsMap n P))) ∨
       ((∀ P, φ P = unitaryConjPureState (Matrix.UnitaryGroup.toLinearIsometryEquiv U)
          (transposePureState P)) ∧
        (¬ ∃ V : Matrix.unitaryGroup (Fin n) ℂ, (V : Matrix (Fin n) (Fin n) ℂ).IsDiag ∧
          ∀ P, φ P = unitaryConjPureState (Matrix.UnitaryGroup.toLinearIsometryEquiv V) P) ∧
        (¬ ∃ V : Matrix.unitaryGroup (Fin n) ℂ, (V : Matrix (Fin n) (Fin n) ℂ).IsDiag ∧
          ∀ P, φ P = unitaryConjPureState (Matrix.UnitaryGroup.toLinearIsometryEquiv V)
            (entryAbsMap n P))) ∨
       ((∀ P, φ P = unitaryConjPureState (Matrix.UnitaryGroup.toLinearIsometryEquiv U)
          (entryAbsMap n P)) ∧
        (¬ ∃ V : Matrix.unitaryGroup (Fin n) ℂ, (V : Matrix (Fin n) (Fin n) ℂ).IsDiag ∧
          ∀ P, φ P = unitaryConjPureState (Matrix.UnitaryGroup.toLinearIsometryEquiv V) P) ∧
        (¬ ∃ V : Matrix.unitaryGroup (Fin n) ℂ, (V : Matrix (Fin n) (Fin n) ℂ).IsDiag ∧
          ∀ P, φ P = unitaryConjPureState (Matrix.UnitaryGroup.toLinearIsometryEquiv V)
            (transposePureState P)))) ∧
      (∀ V : Matrix.unitaryGroup (Fin n) ℂ,
        (V : Matrix (Fin n) (Fin n) ℂ).IsDiag →
        (V : Matrix (Fin n) (Fin n) ℂ) ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 →
        ((∀ P, φ P = unitaryConjPureState (Matrix.UnitaryGroup.toLinearIsometryEquiv V) P) ∨
          (∀ P, φ P = unitaryConjPureState (Matrix.UnitaryGroup.toLinearIsometryEquiv V)
            (transposePureState P)) ∨
          (∀ P, φ P = unitaryConjPureState (Matrix.UnitaryGroup.toLinearIsometryEquiv V)
            (entryAbsMap n P))) → V = U) := by
  have : NeZero n := ⟨by omega⟩; have hn2 : 2 ≤ n := by omega
  obtain ⟨U, hdiag, hU0, hcases⟩ := prop_finite_dim_diagonal hn hφ hfix
  refine ⟨U, hdiag, hU0, ?_, fun V hdiagV hV0 hVcases ↦
    diagonalUnitary_unique_of_eq V U hdiagV hdiag hV0 hU0 hVcases hcases⟩
  rcases hcases with h1 | h2 | h3
  · exact Or.inl ⟨h1, fun ⟨V, hV, h⟩ ↦ (prop_diagonal_cases_disjoint hn2 U V hdiag hV).1 ⟨h1, h⟩,
      fun ⟨V, hV, h⟩ ↦ (prop_diagonal_cases_disjoint hn2 U V hdiag hV).2.1 ⟨h1, h⟩⟩
  · exact Or.inr (Or.inl ⟨h2,
      fun ⟨V, hV, h⟩ ↦ (prop_diagonal_cases_disjoint hn2 V U hV hdiag).1 ⟨h, h2⟩,
      fun ⟨V, hV, h⟩ ↦ (prop_diagonal_cases_disjoint hn2 U V hdiag hV).2.2 ⟨h2, h⟩⟩)
  · exact Or.inr (Or.inr ⟨h3,
      fun ⟨V, hV, h⟩ ↦ (prop_diagonal_cases_disjoint hn2 V U hV hdiag).2.1 ⟨h, h3⟩,
      fun ⟨V, hV, h⟩ ↦ (prop_diagonal_cases_disjoint hn2 V U hV hdiag).2.2 ⟨h, h3⟩⟩)

end PropThreeOne

end Papers.arxiv_2305_05123
