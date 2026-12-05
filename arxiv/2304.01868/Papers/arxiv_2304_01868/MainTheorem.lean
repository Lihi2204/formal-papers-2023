module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Przemysław Berk, Frank Trujillo, "On the
   ergodicity of infinite antisymmetric extensions of symmetric IETs", arXiv:2304.01868,
   https://arxiv.org/abs/2304.01868v1, DOI: https://doi.org/10.4171/jems/1635. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01868.Defs

import Papers.arxiv_2304_01868.CaseAOdd
import Papers.arxiv_2304_01868.CaseBEven
import Papers.arxiv_2304_01868.CaseTwo
import Papers.arxiv_2304_01868.PositionOfCenters
import Papers.arxiv_2304_01868.SymmetricIET

/-!
# Main Ergodicity Theorem for Antisymmetric Extensions of Symmetric IETs

Assembles the full proof of Theorem 2.1 of Przemysław Berk and Frank
Trujillo, *"On the ergodicity of infinite antisymmetric extensions of symmetric IETs"*
(`arXiv:2304.01868v1`, *J. Eur. Math. Soc.*, 2025), under standard Lean axioms:

1. **Positive-loop Veech bridge**
   (`tendsto_ietTotalLength_zero_and_ergodic_unitIETMap_of_pos_loop`):
   Extracts infinitely many disjoint positive Rauzy–Veech cocycle windows from recurrence along a
   positive Rauzy loop `γ`, deducing both total-length decay `|λ^{(m)}| → 0` and unique ergodicity
   (hence Lebesgue ergodicity of `unitIETMap`) via Veech's positive-matrix criterion.
2. **Main full-measure ergodicity theorem (`ae_rvSimplexLebesgue_ergodic_skewProduct_antisym`,
   `ae_rvSimplexMeasure_ergodic_skewProduct_antisym`,
   `ae_ergodic_skewProduct_antisym_stdSymmPerm`)**:
   Combines the renormalization of subinterval centers (`PositionOfCenters.lean`), full-measure
   avoidance of subinterval left endpoints by the orbit of `1/2` (`SymmetricIET.lean`), and the
   three parity/arity regimes (`d = 2` in `CaseTwo.lean`, odd `d ≥ 3` in `CaseAOdd.lean`, and even
   `d ≥ 4` in `CaseBEven.lean`) to prove ergodicity of the `ℤ`-valued skew product
   `T_f(x, r) = (T(x), r + f(x))` with `f = χ_{(0, 1/2)} - χ_{(1/2, 1)}` for Lebesgue-almost every
   symmetric IET on `[0, 1)`.
3. **Joint non-vacuity witness (`exists_symmetric_ergodic_skewProduct_antisym`)**:
   Extracts an explicit existence witness on `rvSimplex 𝒜` for every finite alphabet `𝒜` with
   `2 ≤ Fintype.card 𝒜` and every symmetric permutation pair `π : PermPair 𝒜`.

## Main declarations

- `Papers.arxiv_2304_01868.tendsto_ietTotalLength_zero_and_ergodic_unitIETMap_of_pos_loop`.
- `Papers.arxiv_2304_01868.ae_rvSimplexLebesgue_ergodic_skewProduct_antisym`,
  `Papers.arxiv_2304_01868.ae_rvSimplexMeasure_ergodic_skewProduct_antisym`,
  `Papers.arxiv_2304_01868.ae_ergodic_skewProduct_antisym_stdSymmPerm`.
- `Papers.arxiv_2304_01868.exists_symmetric_ergodic_skewProduct_antisym`.

## Source correspondence

- `one-half_v6_essential_one.tex` (`arXiv:2304.01868v1`):
  - Section 2, Theorem 2.1 and Section 7:
    `ae_rvSimplexLebesgue_ergodic_skewProduct_antisym`,
    `ae_rvSimplexMeasure_ergodic_skewProduct_antisym`,
    `ae_ergodic_skewProduct_antisym_stdSymmPerm`.

## Formalization notes

None in the statement of Theorem 2.1; see `## Formalization Notes` in
`Papers/arxiv_2304_01868/README.md` for intermediate statement discrepancies in Sections 5–7
repaired in `SymmetricIET.lean`, `PositionOfCenters.lean`, `CaseAOdd.lean`, and `CaseBEven.lean`.
-/

public section

namespace Papers.arxiv_2304_01868

open Filter Function MeasureTheory Set
open Dynamics
open scoped ENNReal Topology

section MainResult

variable {𝒜 : Type*} [Fintype 𝒜]

private lemma fvPathMat_pos_length_pos [Nonempty 𝒜] (hd : 2 ≤ Fintype.card 𝒜)
    {π : PermPair 𝒜} {γ : List Bool} (hpos : IsPositiveRauzyPath π γ) :
    0 < γ.length := by
  by_contra h0
  have hnil : γ = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos h0)
  have hnt : Nontrivial 𝒜 := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨α, β, hab⟩ := exists_pair_ne 𝒜
  have h1 := hpos α β
  rw [hnil, fvPathMat_nil] at h1
  have hzero : ((let := Classical.typeDecidableEq 𝒜; (1 : Matrix 𝒜 𝒜 ℤ)) α β) = 0 := by
    classical
    simp [hab]
  omega

private lemma strictMono_add_le {n : ℕ → ℕ} (hn : StrictMono n) (a b : ℕ) :
    n a + b ≤ n (a + b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hlt : n (a + b) < n (a + (b + 1)) := hn (by omega)
    omega

private lemma rvZeroPerm_injective [Nonempty 𝒜] : Function.Injective (rvZeroPerm (𝒜 := 𝒜)) := by
  intro π₁ π₂ h
  have htop : π₁.top = π₂.top := by
    have := congrArg PermPair.top h
    rwa [rvZeroPerm_top, rvZeroPerm_top] at this
  have hα : topRightLabel π₁ = topRightLabel π₂ := by
    rw [topRightLabel_def, topRightLabel_def, htop]
  have hk : π₁.bot (topRightLabel π₁) = π₂.bot (topRightLabel π₂) := by
    have hb := congrArg (fun p : PermPair 𝒜 ↦ p.bot (topRightLabel π₁)) h
    rw [rvZeroPerm_bot_apply, rvZeroPerm_bot_apply] at hb
    conv_rhs at hb => rw [hα]
    exact Fin.ext <| (coe_rvCycle_of_le (k := π₁.bot (topRightLabel π₁))
      (i := π₁.bot (topRightLabel π₁)) le_rfl).symm.trans <|
      (congrArg Fin.val hb).trans (coe_rvCycle_of_le (k := π₂.bot (topRightLabel π₂))
        (i := π₂.bot (topRightLabel π₂)) le_rfl)
  have hbot : π₁.bot = π₂.bot := Equiv.ext fun α ↦ by
    have hb := congrArg (fun p : PermPair 𝒜 ↦ p.bot α) h
    rw [rvZeroPerm_bot_apply, rvZeroPerm_bot_apply, hk] at hb
    exact (rvCycle (π₂.bot (topRightLabel π₂))).injective hb
  exact PermPair.ext htop hbot

private lemma fvStepPerm_injective [Nonempty 𝒜] (t : Bool) :
    Function.Injective (fvStepPerm (𝒜 := 𝒜) t) := by
  cases t with
  | false =>
    intro π₁ π₂ h
    rw [fvStepPerm_false, fvStepPerm_false] at h
    exact rvZeroPerm_injective h
  | true =>
    intro π₁ π₂ h
    rw [fvStepPerm_true, fvStepPerm_true] at h
    have h1 := congrArg PermPair.swap h
    rw [PermPair.swap_swap, PermPair.swap_swap] at h1
    have h3 := congrArg PermPair.swap (rvZeroPerm_injective h1)
    rwa [PermPair.swap_swap, PermPair.swap_swap] at h3

private lemma fvPathPerm_injective [Nonempty 𝒜] (γ : List Bool) :
    Function.Injective (fvPathPerm (𝒜 := 𝒜) γ) := by
  induction γ with
  | nil => intro π₁ π₂ h; simpa using h
  | cons t ts ih =>
    intro π₁ π₂ h
    rw [fvPathPerm_cons, fvPathPerm_cons] at h
    exact fvStepPerm_injective t (ih h)

private lemma ergodic_unitIETMap_of_isUniquelyErgodic_ietRestrictedMap [Nonempty 𝒜]
    {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ} (hℓ_pos : IsPosLengthVec ℓ) (hℓ_sum : ietTotalLength ℓ = 1)
    (hue : IsUniquelyErgodic (ietRestrictedMap π hℓ_pos.nonneg)) :
    Ergodic (unitIETMap π hℓ_pos.nonneg hℓ_sum) unitIntervalMeasure := by
  have : IsProbabilityMeasure (ietSubtypeNormalizedVolume ℓ) :=
    isProbabilityMeasure_ietSubtypeNormalizedVolume hℓ_pos
  have herg_sub : Ergodic (ietRestrictedMap π hℓ_pos.nonneg) (ietSubtypeNormalizedVolume ℓ) :=
    hue.ergodic_of_measurePreserving (measurePreserving_ietSubtypeNormalizedVolume π hℓ_pos.nonneg)
  have hI : ietInterval ℓ = Ico (0 : ℝ) 1 := by rw [ietInterval_def, hℓ_sum]
  let e : ietInterval ℓ ≃ᵐ Ico (0 : ℝ) 1 :=
    { toFun := fun x ↦ ⟨x.1, hI ▸ x.2⟩
      invFun := fun x ↦ ⟨x.1, hI.symm ▸ x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := measurable_subtype_coe.subtype_mk
      measurable_invFun := measurable_subtype_coe.subtype_mk }
  have hmp_e : MeasurePreserving e (ietSubtypeNormalizedVolume ℓ) unitIntervalMeasure := by
    refine ⟨e.measurable, Measure.ext fun s hs ↦ ?_⟩
    rw [Measure.map_apply e.measurable hs, unitIntervalMeasure_apply,
      ietSubtypeNormalizedVolume_apply ℓ (e.measurable hs), hℓ_sum, ENNReal.ofReal_one, inv_one,
      one_mul]
    congr 1
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨e.symm x, ?_, rfl⟩
      simpa using hx
  have hconj : Semiconj e (ietRestrictedMap π hℓ_pos.nonneg) (unitIETMap π hℓ_pos.nonneg hℓ_sum) :=
    fun x ↦ Subtype.ext (by rw [coe_unitIETMap]; rfl)
  exact hmp_e.ergodic_of_ergodic_semiconj herg_sub
    (measurePreserving_unitIETMap π hℓ_pos.nonneg hℓ_sum).measurable hconj

/-- From infinitely many returns along a positive Rauzy loop `γ` at `π`, Veech's positive-matrix
criterion yields both total-length decay `ietTotalLength (rauzyVeechLenIter m π ℓ) → 0` and
Lebesgue ergodicity of `unitIETMap π _ hℓ_sum`. -/
theorem tendsto_ietTotalLength_zero_and_ergodic_unitIETMap_of_pos_loop [Nonempty 𝒜]
    {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π) (hd : 2 ≤ Fintype.card 𝒜)
    {ℓ : 𝒜 → ℝ} (hℓ_sum : ietTotalLength ℓ = 1) (hind : IsInfinitelyRauzyInducible π ℓ)
    {γ : List Bool} (hloop : fvPathPerm γ π = π) (hpos : IsPositiveRauzyPath π γ)
    {n : ℕ → ℕ} (hn_mono : StrictMono n) (hgn : ∀ k, γ.length ≤ n k)
    (hperm : ∀ k, rauzyVeechPermIter (n k) π ℓ = π)
    (hword : ∀ k,
      rvOrbitWord (rauzyVeechPermIter (n k - γ.length) π ℓ)
        (rauzyVeechLenIter (n k - γ.length) π ℓ) γ.length = γ) :
    Tendsto (fun m ↦ ietTotalLength (rauzyVeechLenIter m π ℓ)) atTop (𝓝 0) ∧
      Ergodic (unitIETMap π hind.1.nonneg hℓ_sum) unitIntervalMeasure := by
  have hγ_pos : 0 < γ.length := fvPathMat_pos_length_pos hd hpos
  have hcoc_at : ∀ k, rauzyVeechCocycleMatrix (n k - γ.length) (n k) π ℓ = fvPathMat γ π := by
    intro k
    set m := n k - γ.length
    have hne_shift : ∀ r < γ.length,
        rauzyVeechLenIter r (rauzyVeechPermIter m π ℓ) (rauzyVeechLenIter m π ℓ)
            (topRightLabel (rauzyVeechPermIter r (rauzyVeechPermIter m π ℓ)
              (rauzyVeechLenIter m π ℓ))) ≠
          rauzyVeechLenIter r (rauzyVeechPermIter m π ℓ) (rauzyVeechLenIter m π ℓ)
            (botRightLabel (rauzyVeechPermIter r (rauzyVeechPermIter m π ℓ)
              (rauzyVeechLenIter m π ℓ))) := fun r _ ↦ by
      have hit := rauzyVeechIter_add m r π ℓ
      have hp : rauzyVeechPermIter r (rauzyVeechPermIter m π ℓ) (rauzyVeechLenIter m π ℓ) =
          rauzyVeechPermIter (m + r) π ℓ := (congrArg Prod.fst hit).symm
      have hl : rauzyVeechLenIter r (rauzyVeechPermIter m π ℓ) (rauzyVeechLenIter m π ℓ) =
          rauzyVeechLenIter (m + r) π ℓ := (congrArg Prod.snd hit).symm
      rw [hp, hl]
      exact hind.2 (m + r)
    obtain ⟨hfp, hfm⟩ := fvPathPerm_and_mat_rvOrbitWord hne_shift
    rw [hword k] at hfp hfm
    have hend : rauzyVeechPermIter γ.length (rauzyVeechPermIter m π ℓ)
        (rauzyVeechLenIter m π ℓ) = π := by
      have hp : rauzyVeechPermIter γ.length (rauzyVeechPermIter m π ℓ)
          (rauzyVeechLenIter m π ℓ) = rauzyVeechPermIter (m + γ.length) π ℓ :=
        (congrArg Prod.fst (rauzyVeechIter_add m γ.length π ℓ)).symm
      rw [hp, Nat.sub_add_cancel (hgn k), hperm k]
    have hstart : rauzyVeechPermIter m π ℓ = π :=
      fvPathPerm_injective γ (hfp.trans (hend.trans hloop.symm))
    have hshift := rauzyVeechCocycleMatrix_add_shift m γ.length π ℓ
    rw [Nat.sub_add_cancel (hgn k)] at hshift
    rw [hshift, ← hfm, hstart]
  let n₁ : ℕ → ℕ := fun k ↦ n (k * γ.length) - γ.length
  let n₂ : ℕ → ℕ := fun k ↦ n (k * γ.length)
  have hlt : ∀ k, n₁ k < n₂ k := fun k ↦ by
    dsimp only [n₁, n₂]
    have hle := hgn (k * γ.length)
    omega
  have hstep : ∀ k, n₂ k ≤ n₁ (k + 1) := fun k ↦ by
    dsimp only [n₁, n₂]
    have hadd := strictMono_add_le hn_mono (k * γ.length) γ.length
    have hmul : k * γ.length + γ.length = (k + 1) * γ.length := by ring
    rw [hmul] at hadd
    omega
  have hcoc : ∀ k, rauzyVeechCocycleMatrix (n₁ k) (n₂ k) π ℓ = fvPathMat γ π :=
    fun k ↦ hcoc_at (k * γ.length)
  refine ⟨tendsto_ietTotalLength_zero_of_pos_cocycle hπ hd hind hpos hlt hstep hcoc, ?_⟩
  exact ergodic_unitIETMap_of_isUniquelyErgodic_ietRestrictedMap hind.1 hℓ_sum
    (isUniquelyErgodic_ietRestrictedMap_of_pos_cocycle hπ hd hind hpos hlt hstep hcoc)

/-- **Theorem 2.1 on `rvSimplexLebesgue 𝒜`**: for any finite alphabet
`𝒜` of cardinality `d ≥ 2` and any symmetric combinatorial permutation pair `π : PermPair 𝒜`, for
`rvSimplexLebesgue 𝒜`-almost every length vector `ℓ` on the unit simplex `rvSimplex 𝒜`, the
antisymmetric skew product `T_f(x, r) = (T(x), r + f(x))` with
`f = χ_{(0, 1/2)} - χ_{(1/2, 1)}` is ergodic with respect to
`unitIntervalMeasure.prod Measure.count`. -/
theorem ae_rvSimplexLebesgue_ergodic_skewProduct_antisym
    {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π) (hd : 2 ≤ Fintype.card 𝒜) :
    ∀ᵐ ℓ ∂(rvSimplexLebesgue 𝒜),
      ∃ hℓ : ℓ ∈ rvSimplex 𝒜,
        Ergodic (skewProduct (unitIETMap π hℓ.1.nonneg hℓ.2) antisymCocycleUnit)
          (unitIntervalMeasure.prod (Measure.count : Measure ℤ)) := by
  have : Nonempty 𝒜 := Fintype.card_pos_iff.mp (by omega)
  have hπ_irred := hπ.isIrreduciblePermPair hd
  by_cases hd2 : Fintype.card 𝒜 = 2
  · have hA_meas : MeasurableSet (simplexSetTwo π) := by
      rw [simplexSetTwo_def]
      exact (isOpen_openBoxTwo π).measurableSet.inter measurableSet_rvSimplex
    obtain ⟨γ, hloop, hpos, hcenters⟩ :=
      ae_exists_positions_of_centers_of_pos_measure hπ hd hA_meas
        (simplexSetTwo_subset_rvSimplex π) (rvSimplexLebesgue_simplexSetTwo_pos π hd2)
    filter_upwards [ae_rvSimplexLebesgue_forall_orbit_half_notMem_ietTopLeft π, hcenters] with
      ℓ ⟨hℓ_simp, _, havoid_all⟩ ⟨hind, n, hn_mono, hnk⟩
    refine ⟨hℓ_simp, ?_⟩
    have hℓ_sum : ietTotalLength ℓ = 1 := (mem_rvSimplex_iff.mp hℓ_simp).2
    have hgn : ∀ k, γ.length ≤ n k := fun k ↦ (hnk k).1
    have hperm : ∀ k, rauzyVeechPermIter (n k) π ℓ = π := fun k ↦ (hnk k).2.1
    have htwo : ∀ k, rvProj (rauzyVeechLenIter (n k) π ℓ) ∈ simplexSetTwo π :=
      fun k ↦ (hnk k).2.2.1
    have hword : ∀ k,
        rvOrbitWord (rauzyVeechPermIter (n k - γ.length) π ℓ)
          (rauzyVeechLenIter (n k - γ.length) π ℓ) γ.length = γ := fun k ↦ (hnk k).2.2.2.1
    have hproj_eq : ∀ k,
        rauzyProj π ℓ (n k) '' (Set.range (ietCenter π ℓ) ∪ {1 / 2}) =
          Set.range (rvCenter (n k) π ℓ) ∪
            {ietTotalLength (rauzyVeechLenIter (n k) π ℓ) / 2} := fun k ↦ by
      have hp := (hnk k).2.2.2.2
      rwa [hℓ_sum] at hp
    obtain ⟨htend, herg⟩ := tendsto_ietTotalLength_zero_and_ergodic_unitIETMap_of_pos_loop
      hπ_irred hd hℓ_sum hind hloop hpos hn_mono hgn hperm hword
    have havoid : ∀ m : ℤ,
        (ietRealPerm π hind.1.nonneg ^ m) (1 / 2) ∉ Set.range (ietTopLeft π ℓ) := by
      rintro m ⟨α, hα⟩
      exact havoid_all hind.1.nonneg m α hα.symm
    exact ergodic_skewProduct_antisym_of_two_renorm_of_loop hπ hd2 hℓ_sum hind herg havoid htend
      γ hpos hloop n hn_mono hgn hperm htwo hword hproj_eq
  · rcases Nat.even_or_odd (Fintype.card 𝒜) with hd_even | hd_odd
    · have hd4 : 4 ≤ Fintype.card 𝒜 := by
        rcases hd_even with ⟨m, hm⟩
        omega
      have hA_meas : MeasurableSet (simplexSetEven π) := by
        rw [simplexSetEven_def]
        exact (isOpen_openBoxEven π).measurableSet.inter measurableSet_rvSimplex
      obtain ⟨γ, hloop, hpos, hcenters⟩ :=
        ae_exists_positions_of_centers_of_pos_measure hπ hd hA_meas
          (simplexSetEven_subset_rvSimplex π) (rvSimplexLebesgue_simplexSetEven_pos π (by omega))
      filter_upwards [ae_rvSimplexLebesgue_forall_orbit_half_notMem_ietTopLeft π, hcenters] with
        ℓ ⟨hℓ_simp, _, havoid_all⟩ ⟨hind, n, hn_mono, hnk⟩
      refine ⟨hℓ_simp, ?_⟩
      have hℓ_sum : ietTotalLength ℓ = 1 := (mem_rvSimplex_iff.mp hℓ_simp).2
      have hgn : ∀ k, γ.length ≤ n k := fun k ↦ (hnk k).1
      have hperm : ∀ k, rauzyVeechPermIter (n k) π ℓ = π := fun k ↦ (hnk k).2.1
      have heven : ∀ k, rvProj (rauzyVeechLenIter (n k) π ℓ) ∈ simplexSetEven π :=
        fun k ↦ (hnk k).2.2.1
      have hword : ∀ k,
          rvOrbitWord (rauzyVeechPermIter (n k - γ.length) π ℓ)
            (rauzyVeechLenIter (n k - γ.length) π ℓ) γ.length = γ := fun k ↦ (hnk k).2.2.2.1
      have hproj_eq : ∀ k,
          rauzyProj π ℓ (n k) '' (Set.range (ietCenter π ℓ) ∪ {1 / 2}) =
            Set.range (rvCenter (n k) π ℓ) ∪
              {ietTotalLength (rauzyVeechLenIter (n k) π ℓ) / 2} := fun k ↦ by
        have hp := (hnk k).2.2.2.2
        rwa [hℓ_sum] at hp
      obtain ⟨htend, herg⟩ := tendsto_ietTotalLength_zero_and_ergodic_unitIETMap_of_pos_loop
        hπ_irred hd hℓ_sum hind hloop hpos hn_mono hgn hperm hword
      have havoid : ∀ m : ℤ,
          (ietRealPerm π hind.1.nonneg ^ m) (1 / 2) ∉ Set.range (ietTopLeft π ℓ) := by
        rintro m ⟨α, hα⟩
        exact havoid_all hind.1.nonneg m α hα.symm
      exact ergodic_skewProduct_antisym_of_even_renorm hπ hd_even hd4 hℓ_sum hind herg havoid
        htend hloop hpos hn_mono hgn hperm heven hword hproj_eq
    · have hd3 : 3 ≤ Fintype.card 𝒜 := by omega
      have hA_meas : MeasurableSet (simplexSetOdd 𝒜) := by
        rw [simplexSetOdd_def]
        exact isOpen_openBoxOdd.measurableSet.inter measurableSet_rvSimplex
      obtain ⟨γ, hloop, hpos, hcenters⟩ :=
        ae_exists_positions_of_centers_of_pos_measure hπ hd hA_meas
          (simplexSetOdd_subset_rvSimplex (𝒜 := 𝒜))
          (rvSimplexLebesgue_simplexSetOdd_pos (𝒜 := 𝒜) hd)
      filter_upwards [ae_rvSimplexLebesgue_forall_orbit_half_notMem_ietTopLeft π, hcenters] with
        ℓ ⟨hℓ_simp, _, havoid_all⟩ ⟨hind, n, hn_mono, hnk⟩
      refine ⟨hℓ_simp, ?_⟩
      have hℓ_sum : ietTotalLength ℓ = 1 := (mem_rvSimplex_iff.mp hℓ_simp).2
      have hgn : ∀ k, γ.length ≤ n k := fun k ↦ (hnk k).1
      have hperm : ∀ k, rauzyVeechPermIter (n k) π ℓ = π := fun k ↦ (hnk k).2.1
      have hodd : ∀ k, rvProj (rauzyVeechLenIter (n k) π ℓ) ∈ simplexSetOdd 𝒜 :=
        fun k ↦ (hnk k).2.2.1
      have hword : ∀ k,
          rvOrbitWord (rauzyVeechPermIter (n k - γ.length) π ℓ)
            (rauzyVeechLenIter (n k - γ.length) π ℓ) γ.length = γ := fun k ↦ (hnk k).2.2.2.1
      have hproj_eq : ∀ k,
          rauzyProj π ℓ (n k) '' (Set.range (ietCenter π ℓ) ∪ {1 / 2}) =
            Set.range (rvCenter (n k) π ℓ) ∪
              {ietTotalLength (rauzyVeechLenIter (n k) π ℓ) / 2} := fun k ↦ by
        have hp := (hnk k).2.2.2.2
        rwa [hℓ_sum] at hp
      obtain ⟨htend, herg⟩ := tendsto_ietTotalLength_zero_and_ergodic_unitIETMap_of_pos_loop
        hπ_irred hd hℓ_sum hind hloop hpos hn_mono hgn hperm hword
      have havoid : ∀ m : ℤ,
          (ietRealPerm π hind.1.nonneg ^ m) (1 / 2) ∉ Set.range (ietTopLeft π ℓ) := by
        rintro m ⟨α, hα⟩
        exact havoid_all hind.1.nonneg m α hα.symm
      exact ergodic_skewProduct_antisym_of_odd_renorm_of_loop hπ hd_odd hd3 hℓ_sum hind herg
        havoid htend γ hpos hloop n hn_mono hgn hperm hodd hword hproj_eq

/-- **Theorem 2.1 on `rvSimplexMeasure 𝒜`**: projected-cone
probability measure counterpart of `ae_rvSimplexLebesgue_ergodic_skewProduct_antisym`. -/
theorem ae_rvSimplexMeasure_ergodic_skewProduct_antisym
    {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π) (hd : 2 ≤ Fintype.card 𝒜) :
    ∀ᵐ ℓ ∂(rvSimplexMeasure 𝒜),
      ∃ hℓ : ℓ ∈ rvSimplex 𝒜,
        Ergodic (skewProduct (unitIETMap π hℓ.1.nonneg hℓ.2) antisymCocycleUnit)
          (unitIntervalMeasure.prod (Measure.count : Measure ℤ)) := by
  have : Nonempty 𝒜 := Fintype.card_pos_iff.mp (by omega)
  exact rvSimplexMeasure_ac_rvSimplexLebesgue
    (ae_rvSimplexLebesgue_ergodic_skewProduct_antisym hπ hd)

/-- **Theorem 2.1 for `stdSymmPerm d`**: specialization to the
standard symmetric permutation on `Fin d` for every `d ≥ 2`. -/
theorem ae_ergodic_skewProduct_antisym_stdSymmPerm {d : ℕ} (hd : 2 ≤ d) :
    ∀ᵐ ℓ ∂(rvSimplexLebesgue (Fin d)),
      ∃ hℓ : ℓ ∈ rvSimplex (Fin d),
        Ergodic (skewProduct (unitIETMap (stdSymmPerm d) hℓ.1.nonneg hℓ.2) antisymCocycleUnit)
          (unitIntervalMeasure.prod (Measure.count : Measure ℤ)) :=
  ae_rvSimplexLebesgue_ergodic_skewProduct_antisym (isSymmetricPermPair_stdSymmPerm d)
    (by simpa using hd)

/-- Joint non-vacuity witness for Theorem 2.1: for every finite alphabet `𝒜` with
`2 ≤ Fintype.card 𝒜` and every symmetric permutation pair `π : PermPair 𝒜`, there exists a
normalized positive length vector `ℓ ∈ rvSimplex 𝒜` whose antisymmetric skew product is ergodic
with respect to `unitIntervalMeasure.prod Measure.count`. -/
theorem exists_symmetric_ergodic_skewProduct_antisym
    {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π) (hd : 2 ≤ Fintype.card 𝒜) :
    ∃ (ℓ : 𝒜 → ℝ) (hℓ : ℓ ∈ rvSimplex 𝒜),
      Ergodic (skewProduct (unitIETMap π hℓ.1.nonneg hℓ.2) antisymCocycleUnit)
        (unitIntervalMeasure.prod (Measure.count : Measure ℤ)) := by
  have : Nonempty 𝒜 := Fintype.card_pos_iff.mp (by omega)
  exact (ae_rvSimplexMeasure_ergodic_skewProduct_antisym hπ hd).exists

end MainResult

end Papers.arxiv_2304_01868
