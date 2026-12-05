module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimosthenis Drivaliaris, Nikos Yannakakis,
   "A geometric characterization of range-kernel complementarity", arXiv:2301.08471,
   https://arxiv.org/abs/2301.08471v1, DOI: https://doi.org/10.1016/j.laa.2023.03.014.. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08471.Complementarity
public import Papers.arxiv_2301_08471.ContractionBounds

/-!
# Strong Iterate Convergence and Asymptotic Regularity (`arXiv:2301.08471v1`, Section 3)

Formalization of the iterate-convergence results from Section 3 (`\section{An application}`) of
Dimosthenis Drivaliaris and Nikos Yannakakis, *A geometric characterization of range-kernel
complementarity* (`main.tex`), proved under standard Lean axioms:

1. **Nilpotent asymptotic regularity**: closed-range nonzero nilpotent operators are asymptotically
   regular (`IsNilpotent.isAsymptoticallyRegular`), yet satisfy `generalizedAmplitude A s = π`
   (`Papers.arxiv_2301_08471.generalizedAmplitude_eq_pi_of_isNilpotent`), realized concretely on
   `WithLp 2 (ℓ²(ℤ) × ℓ²(ℤ))` via
`Papers.arxiv_2301_08471.exists_isNilpotent_isAsymptoticallyRegular_generalizedAmplitude_eq_pi`.
2. **Theorem  (`main.tex:286-289`, Note 6)**:
   - Banach-space backward direction without uniform convexity
     (`Papers.arxiv_2301_08471.tendsto_pow_projectionL_of_generalizedAmplitude_lt_pi`,
     `Papers.arxiv_2301_08471.tendsto_pow_of_generalizedAmplitude_lt_pi`): if `T` is
     asymptotically regular, `(1 - T).range` is closed, and
     `generalizedAmplitude (1 - T) s < π`, then `(1 - T).range.IsTopCompl (1 - T).ker` and
     `(T ^ n) x` converges to the projection onto `(1 - T).ker` along `(1 - T).range`.
   - Counterexample and formal disproof of the unguarded forward direction without uniform
     convexity (`Papers.arxiv_2301_08471.exists_tendsto_pow_generalizedAmplitude_eq_pi`,
     `Papers.arxiv_2301_08471.not_theorem_alt_without_uniformConvex`).
   - Repaired forward direction and equivalence under `[UniformConvexSpace X]`
     (`Papers.arxiv_2301_08471.generalizedAmplitude_one_sub_lt_pi_of_tendsto_pow`,
     `Papers.arxiv_2301_08471.tendsto_pow_iff_generalizedAmplitude_lt_pi`).
3. **Limit projection target and uniform-vs-strong convergence (Notes 7 & 8)**:
   - Counterexample and formal disproof of the swapped range/kernel projection target
     (`Papers.arxiv_2301_08471.exists_not_tendsto_pow_projectionL_range`,
     `Papers.arxiv_2301_08471.not_remark_alt_range_projection`).
   - Valid operator-norm convergence implication
     (`Papers.arxiv_2301_08471.isClosed_range_one_sub_of_tendsto_pow_norm`) and counterexample
     and formal disproof of the unguarded converse on `lp (fun _ : ℕ ↦ ℂ) 2`
     (`Papers.arxiv_2301_08471.exists_isClosed_range_one_sub_tendsto_pow_not_norm_tendsto`,
     `Papers.arxiv_2301_08471.not_remark_alt_uniform_convergence`).
4. **Contraction range-kernel complementarity**:
   `Papers.arxiv_2301_08471.isTopCompl_range_ker_one_sub_of_opNorm_le_one`.

## Main declarations and source correspondence

From `main.tex`:

* Section 3 definition (`main.tex:274-276`): `ContinuousLinearMap.IsAsymptoticallyRegular` (from
  `PaperLib.Analysis.Normed.ClosedRangeSplitting`).
* Remark (`main.tex:278-280`): `IsNilpotent.isAsymptoticallyRegular`,
  `Papers.arxiv_2301_08471.generalizedAmplitude_eq_pi_of_isNilpotent`,
  `Papers.arxiv_2301_08471.exists_isNilpotent_isAsymptoticallyRegular_generalizedAmplitude_eq_pi`.
* Theorem  (`main.tex:286-289`, Note 6):
  `Papers.arxiv_2301_08471.tendsto_pow_projectionL_of_generalizedAmplitude_lt_pi`,
  `Papers.arxiv_2301_08471.tendsto_pow_of_generalizedAmplitude_lt_pi`,
  `Papers.arxiv_2301_08471.generalizedAmplitude_one_sub_lt_pi_of_tendsto_pow`,
  `Papers.arxiv_2301_08471.tendsto_pow_iff_generalizedAmplitude_lt_pi`,
  `Papers.arxiv_2301_08471.exists_tendsto_pow_generalizedAmplitude_eq_pi`,
  `Papers.arxiv_2301_08471.not_theorem_alt_without_uniformConvex`.
* Remark (a) (`main.tex:303`, Note 7):
  `Papers.arxiv_2301_08471.tendsto_pow_projectionL_of_generalizedAmplitude_lt_pi`,
  `Papers.arxiv_2301_08471.exists_not_tendsto_pow_projectionL_range`,
  `Papers.arxiv_2301_08471.not_remark_alt_range_projection`.
* Remark (b) (`main.tex:304`, Note 8):
  `Papers.arxiv_2301_08471.isClosed_range_one_sub_of_tendsto_pow_norm`,
  `Papers.arxiv_2301_08471.exists_isClosed_range_one_sub_tendsto_pow_not_norm_tendsto`,
  `Papers.arxiv_2301_08471.not_remark_alt_uniform_convergence`.
* Contraction complementarity (`main.tex:314-326`):
  `Papers.arxiv_2301_08471.isTopCompl_range_ker_one_sub_of_opNorm_le_one`.
-/

public section

namespace Papers.arxiv_2301_08471

open Filter Metric Set Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace

section NilpotentAsymptoticRegularity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Any nonzero closed-range nilpotent operator `A : X →L[ℂ] X` on a complex Banach space has
`generalizedAmplitude A s = π` for every compatible Lumer--Giles semi-inner product `s` (even
though `A.IsAsymptoticallyRegular` holds). -/
theorem generalizedAmplitude_eq_pi_of_isNilpotent [CompleteSpace X]
    {s : X → X → ℂ} (hs : NormedSpace.IsSemiInnerProduct ℂ s)
    {A : X →L[ℂ] X} (hA : A ≠ 0) (hclosed : IsClosed (A.range : Set X))
    (hnil : IsNilpotent A) : generalizedAmplitude A s = Real.pi := by
  obtain ⟨N, hN⟩ := hnil
  have hlim : Tendsto (fun n : ℕ ↦ ‖A ^ n‖ ^ (n : ℝ)⁻¹) atTop (𝓝 0) := by
    refine tendsto_atTop_of_eventually_const (i₀ := max N 1) fun n hn ↦ ?_
    have hpow : A ^ n = 0 := by
      rw [← Nat.sub_add_cancel (le_trans (le_max_left N 1) hn), pow_add, hN, mul_zero]
    have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hpow, norm_zero, Real.zero_rpow (inv_ne_zero hn_pos)]
  exact generalizedAmplitude_eq_pi_of_quasinilpotent hs hA hclosed hlim

private noncomputable def lpTwoIntNilpotentUpper :
    WithLp 2 (lp (fun _ : ℤ ↦ ℂ) 2 × lp (fun _ : ℤ ↦ ℂ) 2) →L[ℂ]
      WithLp 2 (lp (fun _ : ℤ ↦ ℂ) 2 × lp (fun _ : ℤ ↦ ℂ) 2) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ
    (lp (fun _ : ℤ ↦ ℂ) 2) (lp (fun _ : ℤ ↦ ℂ) 2)).symm.toContinuousLinearMap ∘L
    ((ContinuousLinearMap.inl ℂ (lp (fun _ : ℤ ↦ ℂ) 2) (lp (fun _ : ℤ ↦ ℂ) 2) ∘L
      bilateralShift) ∘L WithLp.sndL 2 ℂ (lp (fun _ : ℤ ↦ ℂ) 2) (lp (fun _ : ℤ ↦ ℂ) 2))

/-- Infinite-dimensional nilpotent asymptotically regular witness: on
`WithLp 2 (ℓ²(ℤ) × ℓ²(ℤ))`, `A(x, y) = (U y, 0)` is nonzero, nilpotent (`A ^ 2 = 0`),
asymptotically regular, and has closed range, yet `generalizedAmplitude A s = π` for every
compatible semi-inner product `s`. -/
theorem exists_isNilpotent_isAsymptoticallyRegular_generalizedAmplitude_eq_pi :
    ∃ A : WithLp 2 (lp (fun _ : ℤ ↦ ℂ) 2 × lp (fun _ : ℤ ↦ ℂ) 2) →L[ℂ]
        WithLp 2 (lp (fun _ : ℤ ↦ ℂ) 2 × lp (fun _ : ℤ ↦ ℂ) 2),
      IsNilpotent A ∧ A ≠ 0 ∧ A.IsAsymptoticallyRegular ∧
        IsClosed (A.range : Set (WithLp 2 (lp (fun _ : ℤ ↦ ℂ) 2 × lp (fun _ : ℤ ↦ ℂ) 2))) ∧
        ∀ s : WithLp 2 (lp (fun _ : ℤ ↦ ℂ) 2 × lp (fun _ : ℤ ↦ ℂ) 2) →
            WithLp 2 (lp (fun _ : ℤ ↦ ℂ) 2 × lp (fun _ : ℤ ↦ ℂ) 2) → ℂ,
          NormedSpace.IsSemiInnerProduct ℂ s → generalizedAmplitude A s = Real.pi := by
  let H := WithLp 2 (lp (fun _ : ℤ ↦ ℂ) 2 × lp (fun _ : ℤ ↦ ℂ) 2)
  let A : H →L[ℂ] H := lpTwoIntNilpotentUpper
  have hA_apply : ∀ p : H, A p = WithLp.toLp 2 (bilateralShift p.snd, 0) := fun _ ↦ rfl
  have hA2 : A ^ 2 = 0 := by
    rw [sq]
    ext p
    change A (A p) = 0
    rw [hA_apply p, hA_apply, WithLp.toLp_snd, map_zero]
    rfl
  have hnil : IsNilpotent A := ⟨2, hA2⟩
  have hA_ne : A ≠ 0 := by
    intro h0
    let p : H := WithLp.toLp 2 (0, lp.single 2 (0 : ℤ) (1 : ℂ))
    have hp := congrArg (fun z : H ↦ (z.fst : ℤ → ℂ) (1 : ℤ)) (DFunLike.congr_fun h0 p)
    rw [hA_apply] at hp
    change bilateralShift (lp.single 2 (0 : ℤ) (1 : ℂ)) (1 : ℤ) = 0 at hp
    rw [ContinuousLinearMap.bilateralShift_apply] at hp
    simp at hp
  have hA_range :
      A.range = (WithLp.sndL 2 ℂ (lp (fun _ : ℤ ↦ ℂ) 2) (lp (fun _ : ℤ ↦ ℂ) 2)).ker := by
    ext p
    simp only [LinearMap.mem_range, LinearMap.mem_ker, coe_coe]
    constructor
    · rintro ⟨q, rfl⟩
      change (WithLp.sndL 2 ℂ _ _) (A q) = 0
      rw [hA_apply]
      rfl
    · intro hp
      obtain ⟨u, hu⟩ :=
        Unitary.isUnit_coe (U := ⟨bilateralShift, ContinuousLinearMap.bilateralShift_mem_unitary⟩)
      refine ⟨WithLp.toLp 2 (0, (↑u⁻¹ : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) p.fst), ?_⟩
      rw [hA_apply]
      refine (WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_)
      · simp only [WithLp.toLp_snd]
        change (↑u : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) = bilateralShift at hu
        rw [← hu]
        exact DFunLike.congr_fun u.mul_inv p.fst
      · have hp' : p.snd = 0 := hp
        rw [WithLp.toLp_snd]
        exact hp'.symm
  have hclosed : IsClosed (A.range : Set H) := by
    rw [hA_range]
    exact (WithLp.sndL 2 ℂ _ _).isClosed_ker
  exact ⟨A, hnil, hA_ne, hnil.isAsymptoticallyRegular, hclosed, fun _ hs ↦
    generalizedAmplitude_eq_pi_of_isNilpotent hs hA_ne hclosed hnil⟩

end NilpotentAsymptoticRegularity

section IterateConvergenceCharacterization

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- **Strong iterate convergence to kernel projection from generalized amplitude `< π`**: on any
complex Banach space `X`, if `T` is asymptotically regular, `(1 - T).range` is closed, and
`generalizedAmplitude (1 - T) s < π`, then `(1 - T).range.IsTopCompl (1 - T).ker` and `(T ^ n) x`
converges to the projection onto `(1 - T).ker` parallel to `(1 - T).range`. -/
theorem tendsto_pow_projectionL_of_generalizedAmplitude_lt_pi [CompleteSpace X]
    {s : X → X → ℂ} (hs : NormedSpace.IsSemiInnerProduct ℂ s)
    {T : X →L[ℂ] X} (hreg : T.IsAsymptoticallyRegular)
    (hclosed : IsClosed ((1 - T).range : Set X))
    (hAm : generalizedAmplitude (1 - T) s < Real.pi) :
    ∃ h : (1 - T).range.IsTopCompl (1 - T).ker,
      ∀ x : X, Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop
        (𝓝 (((1 - T).ker).projectionL (1 - T).range h.symm x)) := by
  have h := isTopCompl_range_ker_of_generalizedAmplitude_lt_pi hs hclosed hAm
  exact ⟨h, fun x ↦ tendsto_pow_projectionL_of_isTopCompl T hreg h x⟩

/-- **Pointwise iterate convergence from generalized amplitude `< π`**: on any complex Banach space
`X`, if `T` is asymptotically regular, `(1 - T).range` is closed, and
`generalizedAmplitude (1 - T) s < π`, then `(T ^ n) x` converges for every `x : X`. -/
theorem tendsto_pow_of_generalizedAmplitude_lt_pi [CompleteSpace X]
    {s : X → X → ℂ} (hs : NormedSpace.IsSemiInnerProduct ℂ s)
    {T : X →L[ℂ] X} (hreg : T.IsAsymptoticallyRegular)
    (hclosed : IsClosed ((1 - T).range : Set X))
    (hAm : generalizedAmplitude (1 - T) s < Real.pi) :
    ∀ x : X, ∃ y : X, Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (𝓝 y) := by
  obtain ⟨h, hlim⟩ := tendsto_pow_projectionL_of_generalizedAmplitude_lt_pi hs hreg hclosed hAm
  exact fun x ↦ ⟨_, hlim x⟩

/-- **Generalized amplitude `< π` from pointwise iterate convergence under uniform convexity**: on
a uniformly convex complex Banach space `X`, if `(1 - T).range` is closed and `(T ^ n) x`
converges pointwise for all `x : X`, then `generalizedAmplitude (1 - T) s < π` for every compatible
semi-inner product `s`. -/
theorem generalizedAmplitude_one_sub_lt_pi_of_tendsto_pow [CompleteSpace X] [UniformConvexSpace X]
    {s : X → X → ℂ} (hs : NormedSpace.IsSemiInnerProduct ℂ s)
    {T : X →L[ℂ] X} (hclosed : IsClosed ((1 - T).range : Set X))
    (htend : ∀ x : X, ∃ y : X, Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (𝓝 y)) :
    generalizedAmplitude (1 - T) s < Real.pi := by
  obtain ⟨h, _⟩ := isTopCompl_one_sub_range_ker_of_tendsto_pow T hclosed htend
  exact generalizedAmplitude_lt_pi_of_isTopCompl_range_ker hs h

/-- **Equivalence between strong iterate convergence and `Am(1 - T) < π` under uniform convexity**:
on a uniformly convex complex Banach space `X`, if `T : X →L[ℂ] X` is asymptotically regular and
`(1 - T).range` is closed, then `(T ^ n) x` converges for every `x : X` if and only if
`generalizedAmplitude (1 - T) s < π`. -/
theorem tendsto_pow_iff_generalizedAmplitude_lt_pi [CompleteSpace X] [UniformConvexSpace X]
    {s : X → X → ℂ} (hs : NormedSpace.IsSemiInnerProduct ℂ s)
    {T : X →L[ℂ] X} (hreg : T.IsAsymptoticallyRegular)
    (hclosed : IsClosed ((1 - T).range : Set X)) :
    (∀ x : X, ∃ y : X, Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (𝓝 y)) ↔
      generalizedAmplitude (1 - T) s < Real.pi :=
  ⟨fun htend ↦ generalizedAmplitude_one_sub_lt_pi_of_tendsto_pow hs hclosed htend,
    fun hAm ↦ tendsto_pow_of_generalizedAmplitude_lt_pi hs hreg hclosed hAm⟩

end IterateConvergenceCharacterization

section IterateCounterexamples

/-- **Counterexample omitting uniform convexity for iterate convergence**: on `(Fin 2 → ℂ, ‖·‖_∞)`
(which is finite-dimensional and reflexive, but not uniformly convex), `T := 1 - P` for the oblique
idempotent `P` is asymptotically regular, has closed `(1 - T).range` and
`(1 - T).range.IsTopCompl (1 - T).ker`, and converges uniformly (`T ^ n → T` in operator norm and
pointwise), yet `generalizedAmplitude (1 - T) s = π` for every compatible Lumer--Giles semi-inner
product `s`. -/
theorem exists_tendsto_pow_generalizedAmplitude_eq_pi :
    ∃ T : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ),
      T.IsAsymptoticallyRegular ∧
      IsClosed ((1 - T).range : Set (Fin 2 → ℂ)) ∧
      (1 - T).range.IsTopCompl (1 - T).ker ∧
      Tendsto (fun n : ℕ ↦ T ^ n) atTop (𝓝 T) ∧
      (∀ x : Fin 2 → ℂ, Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (𝓝 (T x))) ∧
      ∀ s : (Fin 2 → ℂ) → (Fin 2 → ℂ) → ℂ,
        NormedSpace.IsSemiInnerProduct ℂ s → generalizedAmplitude (1 - T) s = Real.pi := by
  obtain ⟨P, hP_idem, hP_closed, hP_compl, hP_am⟩ :=
    exists_isTopCompl_range_ker_generalizedAmplitude_eq_pi
  let T : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) := 1 - P
  have h1T : 1 - T = P := sub_sub_cancel 1 P
  have hT_idem : IsIdempotentElem T := by
    rw [IsIdempotentElem]
    dsimp [T]
    rw [mul_sub, mul_one, sub_mul, one_mul, hP_idem.eq, sub_self, sub_zero]
  have hT_pow : ∀ n : ℕ, 1 ≤ n → T ^ n = T := fun n hn ↦ by
    induction n with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
      · simp
      · rw [pow_succ, ih hk, hT_idem.eq]
  have hreg : T.IsAsymptoticallyRegular := fun x ↦ by
    refine tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ ?_
    rw [hT_pow n hn, hT_pow (n + 1) (by omega), sub_self, zero_apply]
  have hnorm_lim : Tendsto (fun n : ℕ ↦ T ^ n) atTop (𝓝 T) :=
    tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ hT_pow n hn
  have hpt_lim : ∀ x : Fin 2 → ℂ, Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (𝓝 (T x)) := fun x ↦
    ((apply ℂ (Fin 2 → ℂ) x).continuous.tendsto T).comp hnorm_lim
  refine ⟨T, hreg, h1T ▸ hP_closed, h1T ▸ hP_compl, hnorm_lim, hpt_lim, fun s hs ↦ ?_⟩
  simpa only [h1T] using hP_am s hs

/-- **Disproof of iterate-convergence equivalence without uniform convexity**: omitting uniform
convexity makes the equivalence between pointwise iterate convergence and
`generalizedAmplitude (1 - T) s < π` false on complex Banach spaces. -/
theorem not_theorem_alt_without_uniformConvex :
    ¬ (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
      (s : X → X → ℂ) (_ : NormedSpace.IsSemiInnerProduct ℂ s) (T : X →L[ℂ] X),
      T.IsAsymptoticallyRegular → IsClosed ((1 - T).range : Set X) →
      ((∀ x : X, ∃ y : X, Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (𝓝 y)) ↔
        generalizedAmplitude (1 - T) s < Real.pi)) := by
  intro h
  obtain ⟨T, hreg, hclosed, _, _, hpt, hAm⟩ := exists_tendsto_pow_generalizedAmplitude_eq_pi
  obtain ⟨s, hsemi⟩ := NormedSpace.exists_isSemiInnerProduct ℂ (Fin 2 → ℂ)
  exact (hAm s hsemi).not_lt
    ((h (Fin 2 → ℂ) s hsemi T hreg hclosed).mp fun x ↦ ⟨T x, hpt x⟩)

/-- **Counterexample refuting convergence to the range projection**: on any nontrivial complex
Banach space `X`, `T = 0` is asymptotically regular with closed `(1 - T).range` and
`generalizedAmplitude (1 - T) s = 0 < π`, and `(T ^ n) x` converges strongly to the projection onto
`(1 - T).ker` along `(1 - T).range` (namely `0`), not to the projection onto `(1 - T).range` along
`(1 - T).ker` (namely `1`). -/
theorem exists_not_tendsto_pow_projectionL_range (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] [Nontrivial X] :
    ∃ T : X →L[ℂ] X,
      T.IsAsymptoticallyRegular ∧
      IsClosed ((1 - T).range : Set X) ∧
      ∃ h : (1 - T).range.IsTopCompl (1 - T).ker,
        (∀ s : X → X → ℂ, NormedSpace.IsSemiInnerProduct ℂ s →
          generalizedAmplitude (1 - T) s = 0 ∧ generalizedAmplitude (1 - T) s < Real.pi) ∧
        (∀ x : X, Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop
          (𝓝 (((1 - T).ker).projectionL (1 - T).range h.symm x))) ∧
        ¬ (∀ x : X, Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop
          (𝓝 ((1 - T).range.projectionL (1 - T).ker h x))) := by
  let T : X →L[ℂ] X := 0
  have hreg : T.IsAsymptoticallyRegular :=
    IsNilpotent.isAsymptoticallyRegular ⟨1, pow_one T⟩
  have h1T : 1 - T = 1 := sub_zero 1
  have hrange : (1 - T).range = ⊤ := by
    rw [h1T, LinearMap.range_eq_top]
    exact fun x ↦ ⟨x, rfl⟩
  have hker : (1 - T).ker = ⊥ := by
    rw [h1T, LinearMap.ker_eq_bot]
    exact fun x y hxy ↦ hxy
  have hclosed : IsClosed ((1 - T).range : Set X) := by
    rw [hrange]
    exact isClosed_univ
  have hcompl : (1 - T).range.IsTopCompl (1 - T).ker :=
    Submodule.IsCompl.isTopCompl_of_isClosed (by rw [hrange, hker]; exact isCompl_top_bot)
      hclosed (1 - T).isClosed_ker
  refine ⟨T, hreg, hclosed, hcompl, fun s hs ↦ ?_, fun x ↦ ?_, fun hbad ↦ ?_⟩
  · have hAm0 : generalizedAmplitude (1 - T) s = 0 :=
      (generalizedAmplitude_eq_zero_of_isUnit hs (by rw [h1T]; exact isUnit_one)).2.2
    exact ⟨hAm0, hAm0 ▸ Real.pi_pos⟩
  · have hproj_zero : ((1 - T).ker).projectionL (1 - T).range hcompl.symm x = 0 := by
      have hmem : ((1 - T).ker).projectionL (1 - T).range hcompl.symm x ∈ (1 - T).ker :=
        Submodule.projectionL_apply_mem hcompl.symm x
      have hmem' : ((1 - T).ker).projectionL (1 - T).range hcompl.symm x ∈ (⊥ : Submodule ℂ X) :=
        hker ▸ hmem
      rwa [Submodule.mem_bot] at hmem'
    rw [hproj_zero]
    exact tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ by
      rw [zero_pow (by omega : n ≠ 0), zero_apply]
  · obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
    have hproj_x0 : (1 - T).range.projectionL (1 - T).ker hcompl x₀ = x₀ :=
      Submodule.projectionL_apply_left hcompl ⟨x₀, hrange ▸ Submodule.mem_top⟩
    have hlim0 : Tendsto (fun n : ℕ ↦ (T ^ n) x₀) atTop (𝓝 0) :=
      tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ by
        rw [zero_pow (by omega : n ≠ 0), zero_apply]
    have hlim_x0 : Tendsto (fun n : ℕ ↦ (T ^ n) x₀) atTop (𝓝 x₀) := by
      have hb := hbad x₀
      rwa [hproj_x0] at hb
    exact hx₀ (tendsto_nhds_unique hlim_x0 hlim0)

/-- **Disproof of convergence to the range projection**: even on complex Hilbert spaces, iterates
of an asymptotically regular operator with closed `(1 - T).range` and
`generalizedAmplitude (1 - T) s < π` need not converge to the projection onto `(1 - T).range` along
`(1 - T).ker`. -/
theorem not_remark_alt_range_projection :
    ¬ (∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
      (s : X → X → ℂ) (_ : NormedSpace.IsSemiInnerProduct ℂ s) (T : X →L[ℂ] X),
      T.IsAsymptoticallyRegular → IsClosed ((1 - T).range : Set X) →
      generalizedAmplitude (1 - T) s < Real.pi →
      ∃ h : (1 - T).range.IsTopCompl (1 - T).ker,
        ∀ x : X, Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop
          (𝓝 ((1 - T).range.projectionL (1 - T).ker h x))) := by
  intro h
  obtain ⟨T, hreg, hclosed, _, hAm, _, hnot⟩ := exists_not_tendsto_pow_projectionL_range ℂ
  obtain ⟨s, hsemi⟩ := NormedSpace.exists_isSemiInnerProduct ℂ ℂ
  obtain ⟨_, hlim⟩ := h ℂ s hsemi T hreg hclosed (hAm s hsemi).2
  exact hnot hlim

/-- **Closed range from uniform iterate convergence**: on any Banach space `X` over a nontrivially
normed field `𝕜`, if `T ^ n` converges in operator norm to `P`, then `(1 - T).range` is closed. -/
theorem isClosed_range_one_sub_of_tendsto_pow_norm {𝕜 : Type*} {X : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (T P : X →L[𝕜] X) (htend : Tendsto (fun n : ℕ ↦ T ^ n) atTop (𝓝 P)) :
    IsClosed ((1 - T).range : Set X) :=
  ContinuousLinearMap.isClosed_range_one_sub_of_tendsto_pow_norm T P htend

/-- **Counterexample showing closed range and strong convergence do not imply norm convergence**:
on `lp (fun _ : ℕ ↦ ℂ) 2` (a uniformly convex Hilbert space), `T = diag(-1 + 1/(n+2))` is a
contraction (`‖T‖ ≤ 1`), is asymptotically regular, has `1 - T` invertible (so `(1 - T).range` is
closed, `(1 - T).range.IsTopCompl (1 - T).ker`, and `generalizedAmplitude (1 - T) s = 0`), and
converges strongly `(T ^ n) x → 0`, yet `T ^ n` does not converge in the operator norm. -/
theorem exists_isClosed_range_one_sub_tendsto_pow_not_norm_tendsto :
    ∃ T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      ‖T‖ ≤ 1 ∧
      IsClosed ((1 - T).range : Set (lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      (1 - T).range.IsTopCompl (1 - T).ker ∧
      T.IsAsymptoticallyRegular ∧
      (∀ x : lp (fun _ : ℕ ↦ ℂ) 2, Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (𝓝 0)) ∧
      (∀ s : lp (fun _ : ℕ ↦ ℂ) 2 → lp (fun _ : ℕ ↦ ℂ) 2 → ℂ,
        NormedSpace.IsSemiInnerProduct ℂ s → generalizedAmplitude (1 - T) s = 0) ∧
      ¬ ∃ P : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
        Tendsto (fun n : ℕ ↦ T ^ n) atTop (𝓝 P) := by
  obtain ⟨T, hunit, hclosed, hcompl, hreg, hstrong, hnorm, hno_norm⟩ :=
    lpTwo_diag_asymptoticallyRegular_nonnorm_witness
  have hT_le : ‖T‖ ≤ 1 := by
    simpa only [pow_one] using (hnorm 1).le
  exact ⟨T, hT_le, hclosed, hcompl, hreg, hstrong, fun _ hs ↦
    (generalizedAmplitude_eq_zero_of_isUnit hs hunit).2.2, hno_norm⟩

/-- **Disproof of uniform iterate convergence from strong convergence and closed range**: even on a
complex Hilbert space, an asymptotically regular operator with strongly convergent iterates and
closed `(1 - T).range` need not converge in operator norm. -/
theorem not_remark_alt_uniform_convergence :
    ¬ (∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
      (T : X →L[ℂ] X),
      T.IsAsymptoticallyRegular →
      (∀ x : X, ∃ y : X, Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (𝓝 y)) →
      IsClosed ((1 - T).range : Set X) →
      ∃ P : X →L[ℂ] X, Tendsto (fun n : ℕ ↦ T ^ n) atTop (𝓝 P)) := by
  intro h
  obtain ⟨T, _, hclosed, _, hreg, hstrong, _, hno_norm⟩ :=
    exists_isClosed_range_one_sub_tendsto_pow_not_norm_tendsto
  exact hno_norm (h (lp (fun _ : ℕ ↦ ℂ) 2) T hreg (fun x ↦ ⟨0, hstrong x⟩) hclosed)

end IterateCounterexamples

section ContractionComplementarity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Any contraction `T : X →L[ℂ] X` (`‖T‖ ≤ 1`) on a complex Banach space `X` with closed range
`R(1 - T)` satisfies `(1 - T).range.IsTopCompl (1 - T).ker` (no reflexivity required). -/
theorem isTopCompl_range_ker_one_sub_of_opNorm_le_one [CompleteSpace X]
    {T : X →L[ℂ] X} (hT : ‖T‖ ≤ 1) (hclosed : IsClosed ((1 - T).range : Set X)) :
    (1 - T).range.IsTopCompl (1 - T).ker := by
  obtain ⟨s, hs⟩ := NormedSpace.exists_isSemiInnerProduct ℂ X
  exact isTopCompl_range_ker_of_generalizedAmplitude_lt_pi hs hclosed
    ((generalizedAmplitude_one_sub_le_pi_div_two_of_opNorm_le_one hs hT).trans_lt
      (by linarith [Real.pi_pos]))

end ContractionComplementarity

end Papers.arxiv_2301_08471
