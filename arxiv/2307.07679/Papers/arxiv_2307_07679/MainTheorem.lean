module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason M. Klusowski, Jonathan W. Siegel,
   "Sharp Convergence Rates for Matching Pursuit", arXiv:2307.07679 (v1),
   https://arxiv.org/abs/2307.07679, DOI: https://doi.org/10.1109/tit.2025.3564227.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2307_07679.FirstPart
public import Papers.arxiv_2307_07679.Mollification

/-!
# Sharp Lower Bound for Matching Pursuit (`Theorem main-theorem`)

Combines `first_part_main_proposition` and `second_part_main_proposition` to establish the sharp
worst-case convergence lower bound of Klusowski and Siegel (`arXiv:2307.07679v1`):
1. `main_theorem_lp2`: in `SeqL2 = ℓ²(ℕ)`, for every `α > alphaStar` there exist a symmetric unit
   dictionary `D`, nonzero `f ∈ K₁(D)`, `C > 0`, and unique matching pursuit iterates satisfying
   `‖f - fSeq n‖ ≥ C ‖f‖_{K₁(D)} n^{-α}` for all `n ≥ 1`.
2. `main_theorem`: transfers `main_theorem_lp2` to any real infinite-dimensional Hilbert space `H`
   via `InnerProductSpace.exists_linearIsometry_lp_two_of_not_finiteDimensional`, parameterized by
   any root `γ > 1` of Sil'nichenko's equation `\eqref{gamma-equation}`.
3. `main_theorem_finiteDim_obstruction` and `main_theorem_finiteDim_counterexample`: proves that
   no polynomial lower bound holds in any finite-dimensional real Hilbert space for nonzero
   `f ∈ K₁(D)`, exhibiting `H = EuclideanSpace ℝ (Fin 2)` and `finTwoOrthoDict` as a refutation of
   the unguarded finite-dimensional reading of `Theorem main-theorem`
   (`matching-pursuit.tex:264–269`).
4. `main_theorem_nonvacuity`: proves `¬ FiniteDimensional ℝ SeqL2` and exhibits a joint witness
   inhabiting all standing hypotheses of `main_theorem`.

Every result in this module is proved unconditionally under standard Lean axioms.

## Main declarations

* `main_theorem_lp2`
* `main_theorem`
* `main_theorem_finiteDim_obstruction`
* `main_theorem_finiteDim_counterexample`
* `main_theorem_nonvacuity`

## Source correspondence

`matching-pursuit.tex` (`arXiv:2307.07679v1`):
* `main-theorem` (lines 264–269), `beta-condition` (line 283), `eq-192` (line 287).
-/

public section

noncomputable section

open scoped InnerProductSpace RealInnerProductSpace
open Set

namespace Papers.arxiv_2307_07679

private lemma isPureGreedyRealization_image_linearIsometry_unique
    {H₀ H₁ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    {D₀ : Set H₀} {f₀ : H₀} {fSeq₀ dSeq₀ : ℕ → H₀}
    (huniq₀ : ∀ fSeq'' dSeq'',
      InnerProductSpace.IsPureGreedyRealization D₀ f₀ fSeq'' dSeq'' →
        (∀ n : ℕ, fSeq'' n = fSeq₀ n) ∧ ∀ n : ℕ, dSeq'' (n + 1) = dSeq₀ (n + 1))
    (Φ : H₀ →ₗᵢ[ℝ] H₁) {fSeq' dSeq' : ℕ → H₁}
    (hPG' : InnerProductSpace.IsPureGreedyRealization (Φ '' D₀) (Φ f₀) fSeq' dSeq') :
    (∀ n : ℕ, fSeq' n = (Φ ∘ fSeq₀) n) ∧
      ∀ n : ℕ, dSeq' (n + 1) = (Φ ∘ dSeq₀) (n + 1) := by
  classical
  rw [InnerProductSpace.isPureGreedyRealization_iff] at hPG'
  have hd_ex : ∀ m : ℕ, ∃ d ∈ D₀, Φ d = dSeq' (m + 1) := fun m ↦ (hPG'.2 m).1.1
  let dPull : ℕ → H₀ := fun n ↦ Classical.choose (hd_ex (n - 1))
  have hdPull_mem : ∀ m : ℕ, dPull (m + 1) ∈ D₀ := fun m ↦
    (Classical.choose_spec (hd_ex m)).1
  have hdPull_eq : ∀ m : ℕ, Φ (dPull (m + 1)) = dSeq' (m + 1) := fun m ↦
    (Classical.choose_spec (hd_ex m)).2
  let fPull : ℕ → H₀ := Nat.rec 0 fun m acc ↦
    acc + ⟪f₀ - acc, dPull (m + 1)⟫_ℝ • dPull (m + 1)
  have hfPull_eq : ∀ n : ℕ, Φ (fPull n) = fSeq' n := by
    intro n
    induction n with
    | zero => simpa [fPull] using hPG'.1.symm
    | succ m ih =>
      change Φ (fPull m + ⟪f₀ - fPull m, dPull (m + 1)⟫_ℝ • dPull (m + 1)) = fSeq' (m + 1)
      rw [map_add, map_smul, ih, hdPull_eq m, ← Φ.inner_map_map (f₀ - fPull m) (dPull (m + 1)),
        map_sub, ih, hdPull_eq m, ← (hPG'.2 m).2]
  have hPG_pull : InnerProductSpace.IsPureGreedyRealization D₀ f₀ fPull dPull := by
    rw [InnerProductSpace.isPureGreedyRealization_iff]
    refine ⟨rfl, fun m ↦ ⟨⟨hdPull_mem m, fun d' hd' ↦ ?_⟩, rfl⟩⟩
    rw [← Φ.inner_map_map (f₀ - fPull m) d', ← Φ.inner_map_map (f₀ - fPull m) (dPull (m + 1)),
      map_sub, hfPull_eq m, hdPull_eq m]
    exact (hPG'.2 m).1.2 (Φ d') ⟨d', hd', rfl⟩
  obtain ⟨hf_u, hd_u⟩ := huniq₀ fPull dPull hPG_pull
  refine ⟨fun n ↦ ?_, fun m ↦ ?_⟩
  · simpa [hfPull_eq n] using congrArg Φ (hf_u n)
  · simpa [hdPull_eq m] using congrArg Φ (hd_u m)

/-- Sharp lower bound in `SeqL2 = ℓ²(ℕ)`: for every `α > alphaStar`, there exist a symmetric
unit dictionary `D`, nonzero `f ∈ K₁(D)`, `C > 0`, and unique matching pursuit sequences `(fSeq,
dSeq)` satisfying `‖f - fSeq n‖ ≥ C ‖f‖_{K₁(D)} n^{-α}` for all `n ≥ 1`. -/
theorem main_theorem_lp2 {α : ℝ} (hα : alphaStar < α) :
    ∃ (D : Set SeqL2) (f : SeqL2) (fSeq dSeq : ℕ → SeqL2) (C : ℝ),
      0 < C ∧
      InnerProductSpace.IsSymmetricUnitDictionary D ∧
      InnerProductSpace.MemVariationSpace D f ∧
      f ≠ 0 ∧
      0 < InnerProductSpace.variationNorm D f ∧
      InnerProductSpace.IsPureGreedyRealization D f fSeq dSeq ∧
      InnerProductSpace.IsResidualPureGreedyRealization D f
        (fun n ↦ f - fSeq n) (fun n ↦ -dSeq n) ∧
      (∀ fSeq' dSeq', InnerProductSpace.IsPureGreedyRealization D f fSeq' dSeq' →
        (∀ n : ℕ, fSeq' n = fSeq n) ∧ ∀ n : ℕ, dSeq' (n + 1) = dSeq (n + 1)) ∧
      (∀ n : ℕ, 1 ≤ n →
        C * InnerProductSpace.variationNorm D f * (n : ℝ) ^ (-α) ≤ ‖f - fSeq n‖) := by
  let β : ℝ := if 1 / 2 ≤ α then 5 / 16 else (betaStar + (1 / 2 - α)) / 2
  have hα_half : 1 / 2 - α < betaStar := by
    rw [alphaStar_eq_half_sub_betaStar] at hα
    linarith
  have hβ0 : 0 < β := by
    by_cases h : 1 / 2 ≤ α
    · simp only [β, h, ↓reduceIte]; norm_num
    · simp only [β, h, ↓reduceIte]
      have : α < 1 / 2 := not_le.mp h
      linarith [betaStar_pos]
  have hβstar : β < betaStar := by
    by_cases h : 1 / 2 ≤ α
    · simp only [β, h, ↓reduceIte]; exact five_sixteenths_lt_betaStar
    · simp only [β, h, ↓reduceIte]; linarith
  have hβhalf : β < 1 / 2 := hβstar.trans betaStar_lt_half
  have hα_exp : 1 / 2 - β < α := by
    by_cases h : 1 / 2 ≤ α
    · simp only [β, h, ↓reduceIte]; linarith
    · simp only [β, h, ↓reduceIte]; linarith
  have hβcond : betaCondition β := (betaCondition_iff_lt_betaStar hβ0 hβhalf).mpr hβstar
  obtain ⟨φ, hφ_smooth, hφ_nn, hφ_van, hφ_eq1, hφ_in1, hφ_in2⟩ :=
    second_part_main_proposition hβ0 hβhalf hβcond
  obtain ⟨K₀, hK₀2, hK⟩ := first_part_main_proposition hβ0 hβhalf hφ_smooth.contDiffOn
    hφ_nn hφ_van hφ_eq1 hφ_in1 hφ_in2
  obtain ⟨_, N₀, _, hN⟩ := hK K₀ le_rfl
  obtain ⟨ε₀, hε₀_pos, _, hε⟩ := hN N₀ le_rfl
  obtain ⟨_, _, hD, hf_mem, hf_ne, hvar_pos, hnorm, hPG, hRes, huniq⟩ :=
    hε (ε₀ / 2) ⟨half_pos hε₀_pos, half_lt_self hε₀_pos⟩
  set D := worstCaseDict β φ K₀ N₀ (ε₀ / 2)
  set f := rSeq β φ K₀ N₀
  set fSeq : ℕ → SeqL2 := fun n ↦ f - rSeq β φ K₀ (N₀ + n)
  set dSeqPG : ℕ → SeqL2 := fun n ↦ dSeq β φ K₀ (N₀ + n)
  set C : ℝ := ((N₀ + 2 : ℕ) : ℝ) ^ (-1 / 2 + β) / InnerProductSpace.variationNorm D f
  have hC_pos : 0 < C := div_pos (by positivity) hvar_pos
  have hRes' : InnerProductSpace.IsResidualPureGreedyRealization D f
      (fun n ↦ f - fSeq n) (fun n ↦ -dSeqPG n) := by
    have hsub : (fun n : ℕ ↦ f - fSeq n) = fun n ↦ rSeq β φ K₀ (N₀ + n) :=
      funext fun n ↦ sub_sub_cancel _ _
    rw [hsub]
    exact hRes
  refine ⟨D, f, fSeq, dSeqPG, C, hC_pos, hD, hf_mem, hf_ne, hvar_pos, hPG, hRes', huniq, ?_⟩
  intro n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN2_pos : (0 : ℝ) < ((N₀ + 2 : ℕ) : ℝ) := by positivity
  have hle_mul : ((N₀ + n + 1 : ℕ) : ℝ) ≤ ((N₀ + 2 : ℕ) : ℝ) * (n : ℝ) := by
    have hN0_nn : (0 : ℝ) ≤ N₀ := by positivity
    push_cast
    nlinarith
  have hexp_neg : -1 / 2 + β ≤ 0 := by linarith
  have hrpow1 : ((N₀ + 2 : ℕ) : ℝ) ^ (-1 / 2 + β) * (n : ℝ) ^ (-1 / 2 + β) ≤
      ((N₀ + n + 1 : ℕ) : ℝ) ^ (-1 / 2 + β) := by
    rw [← Real.mul_rpow hN2_pos.le hn_pos.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hle_mul hexp_neg
  have hrpow2 : (n : ℝ) ^ (-α) ≤ (n : ℝ) ^ (-1 / 2 + β) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
  have hmul : C * InnerProductSpace.variationNorm D f = ((N₀ + 2 : ℕ) : ℝ) ^ (-1 / 2 + β) := by
    dsimp [C]
    exact div_mul_cancel₀ _ hvar_pos.ne'
  rw [hmul, hnorm n]
  calc ((N₀ + 2 : ℕ) : ℝ) ^ (-1 / 2 + β) * (n : ℝ) ^ (-α)
      ≤ ((N₀ + 2 : ℕ) : ℝ) ^ (-1 / 2 + β) * (n : ℝ) ^ (-1 / 2 + β) :=
        mul_le_mul_of_nonneg_left hrpow2 (by positivity)
    _ ≤ ((N₀ + n + 1 : ℕ) : ℝ) ^ (-1 / 2 + β) := hrpow1

/-- `Theorem main-theorem` (`matching-pursuit.tex:264–269`) in any infinite-dimensional real
Hilbert space `H`: for every `γ > 1` solving `\eqref{gamma-equation}` and every
`α > γ / (2 * (2 + γ))`, there exist a symmetric unit dictionary `D ⊆ H`, a nonzero element
`f ∈ K₁(D)`, a constant `C > 0`, and unique matching pursuit iterates `(fSeq, dSeq)` satisfying
`‖f - fSeq n‖ ≥ C ‖f‖_{K₁(D)} n^{-α}` for all `n ≥ 1`. -/
theorem main_theorem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hinf : ¬ FiniteDimensional ℝ H) {γ α : ℝ} (hγ1 : 1 < γ) (hγeq : silnichenkoEq γ)
    (hα : γ / (2 * (2 + γ)) < α) :
    ∃ (D : Set H) (f : H) (fSeq dSeq : ℕ → H) (C : ℝ),
      0 < C ∧
      InnerProductSpace.IsSymmetricUnitDictionary D ∧
      InnerProductSpace.MemVariationSpace D f ∧
      f ≠ 0 ∧
      0 < InnerProductSpace.variationNorm D f ∧
      InnerProductSpace.IsPureGreedyRealization D f fSeq dSeq ∧
      InnerProductSpace.IsResidualPureGreedyRealization D f
        (fun n ↦ f - fSeq n) (fun n ↦ -dSeq n) ∧
      (∀ fSeq' dSeq', InnerProductSpace.IsPureGreedyRealization D f fSeq' dSeq' →
        (∀ n : ℕ, fSeq' n = fSeq n) ∧ ∀ n : ℕ, dSeq' (n + 1) = dSeq (n + 1)) ∧
      (∀ n : ℕ, 1 ≤ n →
        C * InnerProductSpace.variationNorm D f * (n : ℝ) ^ (-α) ≤ ‖f - fSeq n‖) := by
  have hγ_eq : γ = gammaStar :=
    existsUnique_gammaStar.unique ⟨hγ1, hγeq⟩ ⟨gammaStar_gt_one, silnichenkoEq_gammaStar⟩
  have hα' : alphaStar < α := by
    rw [alphaStar_def, alphaOfGamma_def, ← hγ_eq]
    exact hα
  obtain ⟨D₀, f₀, fSeq₀, dSeq₀, C, hC, hD₀, hf₀_mem, hf₀_ne, hvar₀_pos, hPG₀, _, huniq₀, hlb₀⟩ :=
    main_theorem_lp2 hα'
  obtain ⟨Φ⟩ := InnerProductSpace.exists_linearIsometry_lp_two_of_not_finiteDimensional hinf
  have hD : InnerProductSpace.IsSymmetricUnitDictionary (Φ '' D₀) :=
    InnerProductSpace.isSymmetricUnitDictionary_image_linearIsometry hD₀ Φ
  have hf_mem : InnerProductSpace.MemVariationSpace (Φ '' D₀) (Φ f₀) :=
    (InnerProductSpace.memVariationSpace_image_linearIsometry_iff Φ).mpr hf₀_mem
  have hf_ne : Φ f₀ ≠ 0 := fun h ↦ hf₀_ne (Φ.injective (by simpa using h))
  have hvar_eq : InnerProductSpace.variationNorm (Φ '' D₀) (Φ f₀) =
      InnerProductSpace.variationNorm D₀ f₀ :=
    InnerProductSpace.variationNorm_image_linearIsometry D₀ Φ f₀
  have hvar_pos : 0 < InnerProductSpace.variationNorm (Φ '' D₀) (Φ f₀) :=
    hvar_eq ▸ hvar₀_pos
  have hPG : InnerProductSpace.IsPureGreedyRealization (Φ '' D₀) (Φ f₀) (Φ ∘ fSeq₀) (Φ ∘ dSeq₀) :=
    hPG₀.image_linearIsometry Φ
  have hRes : InnerProductSpace.IsResidualPureGreedyRealization (Φ '' D₀) (Φ f₀)
      (fun n ↦ Φ f₀ - (Φ ∘ fSeq₀) n) (fun n ↦ -(Φ ∘ dSeq₀) n) := by
    rw [InnerProductSpace.isResidualPureGreedyRealization_iff_isPureGreedyRealization hD]
    have h1 : (fun n : ℕ ↦ Φ f₀ - (Φ f₀ - (Φ ∘ fSeq₀) n)) = Φ ∘ fSeq₀ :=
      funext fun n ↦ sub_sub_cancel _ _
    have h2 : (fun n : ℕ ↦ -(-(Φ ∘ dSeq₀) n)) = Φ ∘ dSeq₀ := funext fun n ↦ neg_neg _
    rwa [h1, h2]
  refine ⟨Φ '' D₀, Φ f₀, Φ ∘ fSeq₀, Φ ∘ dSeq₀, C, hC, hD, hf_mem, hf_ne, hvar_pos, hPG, hRes,
    fun fSeq' dSeq' hPG' ↦ isPureGreedyRealization_image_linearIsometry_unique huniq₀ Φ hPG',
    fun n hn ↦ ?_⟩
  rw [hvar_eq]
  change _ ≤ ‖Φ f₀ - Φ (fSeq₀ n)‖
  rw [← map_sub Φ f₀ (fSeq₀ n), Φ.norm_map]
  exact hlb₀ n hn

/-- General finite-dimensional obstruction: in any finite-dimensional real Hilbert space `H`,
no nonzero element `f ∈ K₁(D)` of a symmetric unit dictionary admits a polynomial lower bound
`‖f - fSeq n‖ ≥ C ‖f‖_{K₁(D)} n^{-α}` for `C > 0`. -/
theorem main_theorem_finiteDim_obstruction {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {D : Set H} (hD : InnerProductSpace.IsSymmetricUnitDictionary D) {f : H}
    (hf : InnerProductSpace.MemVariationSpace D f) (hne : f ≠ 0) {fSeq dSeq : ℕ → H}
    (hPG : InnerProductSpace.IsPureGreedyRealization D f fSeq dSeq) {C : ℝ} (hC : 0 < C)
    (α : ℝ) :
    ¬ ∀ n : ℕ, 1 ≤ n →
      C * InnerProductSpace.variationNorm D f * (n : ℝ) ^ (-α) ≤ ‖f - fSeq n‖ :=
  InnerProductSpace.not_pureGreedy_rpow_lower_bound_of_finiteDimensional hD hf hne hPG hC α

/-- Explicit finite-dimensional counterexample (`README.md#formalization-notes`) on
`H = EuclideanSpace ℝ (Fin 2)`
refuting the unguarded literal reading of `Theorem main-theorem` (`matching-pursuit.tex:264–269`)
when `¬ FiniteDimensional ℝ H` is omitted: (1) for `γ = gammaStar` and `α = 1 > α*`, no
symmetric unit dictionary `D ⊆ H`, nonzero `f ∈ K₁(D)`, realization `(fSeq, dSeq)`, and `C > 0`
can satisfy the polynomial lower bound; (2) the signed orthonormal basis dictionary
`finTwoOrthoDict` on `f = e₀ + (1/2) • e₁` terminates identically at `n = 2`. -/
theorem main_theorem_finiteDim_counterexample :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H),
      FiniteDimensional ℝ H ∧
      ∃ γ : ℝ, 1 < γ ∧ silnichenkoEq γ ∧
      ∃ α : ℝ, γ / (2 * (2 + γ)) < α ∧
        (¬ ∃ (D : Set H) (f : H) (fSeq dSeq : ℕ → H) (C : ℝ),
          0 < C ∧
          InnerProductSpace.IsSymmetricUnitDictionary D ∧
          InnerProductSpace.MemVariationSpace D f ∧
          f ≠ 0 ∧
          InnerProductSpace.IsPureGreedyRealization D f fSeq dSeq ∧
          (∀ n : ℕ, 1 ≤ n →
            C * InnerProductSpace.variationNorm D f * (n : ℝ) ^ (-α) ≤ ‖f - fSeq n‖)) ∧
        (let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
         let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
         let f : EuclideanSpace ℝ (Fin 2) := e0 + (1 / 2 : ℝ) • e1
         let dSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ if n = 1 then e0 else e1
         let fSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦
           if n = 0 then 0 else if n = 1 then e0 else f
         InnerProductSpace.IsSymmetricUnitDictionary InnerProductSpace.finTwoOrthoDict ∧
           InnerProductSpace.MemVariationSpace InnerProductSpace.finTwoOrthoDict f ∧
           f ≠ 0 ∧
           0 < InnerProductSpace.variationNorm InnerProductSpace.finTwoOrthoDict f ∧
           InnerProductSpace.IsPureGreedyRealization InnerProductSpace.finTwoOrthoDict f fSeq dSeq ∧
           ∀ n ≥ 2, ‖f - fSeq n‖ = 0) := by
  have hα_lt : gammaStar / (2 * (2 + gammaStar)) < 1 := by
    rw [← alphaOfGamma_def, ← alphaStar_def]
    exact alphaStar_lt_half.trans (by norm_num)
  refine ⟨EuclideanSpace ℝ (Fin 2), inferInstance, inferInstance, inferInstance, inferInstance,
    gammaStar, gammaStar_gt_one, silnichenkoEq_gammaStar, 1, hα_lt, ?_, ?_⟩
  · rintro ⟨D, f, fSeq, dSeq, C, hC, hD, hf_mem, hne, hPG, hlb⟩
    exact main_theorem_finiteDim_obstruction hD hf_mem hne hPG hC 1 hlb
  · let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let f : EuclideanSpace ℝ (Fin 2) := e0 + (1 / 2 : ℝ) • e1
    let dSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ if n = 1 then e0 else e1
    let fSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦
      if n = 0 then 0 else if n = 1 then e0 else f
    have hD := InnerProductSpace.isSymmetricUnitDictionary_finTwoOrthoDict
    have he0 : e0 ∈ InnerProductSpace.finTwoOrthoDict := Or.inl rfl
    have he1 : e1 ∈ InnerProductSpace.finTwoOrthoDict := Or.inr (Or.inr (Or.inl rfl))
    have hf_span : f ∈ Submodule.span ℝ InnerProductSpace.finTwoOrthoDict :=
      Submodule.add_mem _ (Submodule.subset_span he0)
        (Submodule.smul_mem _ _ (Submodule.subset_span he1))
    have hf_mem : InnerProductSpace.MemVariationSpace InnerProductSpace.finTwoOrthoDict f :=
      InnerProductSpace.memVariationSpace_of_mem_span hD ⟨e0, he0⟩ hf_span
    have hf_ne : f ≠ 0 := by
      intro h0
      have hcoord : f 0 = 0 := by rw [h0]; simp
      have hval : f 0 = 1 := by simp [f, e0, e1]
      linarith
    have hvar_pos : 0 < InnerProductSpace.variationNorm InnerProductSpace.finTwoOrthoDict f :=
      InnerProductSpace.variationNorm_pos_of_ne_zero hD hf_mem hf_ne
    obtain ⟨hPG, hterm⟩ := InnerProductSpace.pureGreedy_finTwoOrthoDict_terminates
    exact ⟨hD, hf_mem, hf_ne, hvar_pos, hPG, hterm⟩

/-- Standing-hypothesis non-vacuity: `SeqL2 = ℓ²(ℕ)` is infinite-dimensional and `gammaStar > 1`
solves Sil'nichenko's equation `\eqref{gamma-equation}`, so all hypotheses of `main_theorem` are
jointly inhabited. -/
theorem main_theorem_nonvacuity :
    ¬ FiniteDimensional ℝ SeqL2 ∧
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H),
        ¬ FiniteDimensional ℝ H ∧
        ∃ γ : ℝ, 1 < γ ∧ silnichenkoEq γ ∧
        ∃ α : ℝ, γ / (2 * (2 + γ)) < α := by
  have hinf : ¬ FiniteDimensional ℝ SeqL2 := by
    intro hfin
    let r : ℕ := Module.finrank ℝ SeqL2
    have horth : Orthonormal ℝ (fun i : Fin (r + 1) ↦ stdBasis i.1) := by
      rw [orthonormal_iff_ite]
      intro i j
      by_cases hij : i = j
      · subst hij; simp
      · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
        simpa [hij] using inner_stdBasis_of_ne hne
    have hcard := horth.linearIndependent.fintype_card_le_finrank
    simp [r] at hcard
  have hα_lt : gammaStar / (2 * (2 + gammaStar)) < 1 := by
    rw [← alphaOfGamma_def, ← alphaStar_def]
    exact alphaStar_lt_half.trans (by norm_num)
  exact ⟨hinf, SeqL2, inferInstance, inferInstance, inferInstance, hinf,
    gammaStar, gammaStar_gt_one, silnichenkoEq_gammaStar, 1, hα_lt⟩

end Papers.arxiv_2307_07679

end
