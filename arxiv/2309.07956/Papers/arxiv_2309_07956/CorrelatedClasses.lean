module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mykola Semenyakin, Yevheniia Cheipesh, and
   Yaroslav Herasymenko, "Classifying fermionic states via many-body correlation measures",
   arXiv:2309.07956v3, https://arxiv.org/abs/2309.07956v3, DOI:
   https://doi.org/10.22331/q-2025-04-15-1705, Quantum 9, 1705 (2025). Original paper copyright
   (c) 2025 Mykola Semenyakin, Yevheniia Cheipesh, and Yaroslav Herasymenko, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of CC BY 4.0 at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Papers.arxiv_2309_07956.Hamiltonians
public import Papers.arxiv_2309_07956.SingleParticleInvariance
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hamming-Diameter Criteria, Configuration-Interaction Subspaces, and Twisted-Purity Bounds

Formalizes *Meaning of $\mathcal{G}_k$ classification* (Eqs. (12)–(15), lines 202–248) and
Appendix F (Eqs. (61)–(66), lines 708–735) of *Classifying fermionic states via many-body
correlation measures* (`arXiv:2309.07956v3`) under standard Lean axioms.

## Main declarations

* **Eqs. (12)–(13)**:
  `HasBoundedHammingDiameter`, `hasBoundedHammingDiameter_iff_real`,
  `hasBoundedHammingDiameter_iff_card_sdiff`, `half_card_symmDiff_lt_iff_card_sdiff_lt`,
  `sum_monomials_twoCopyState_eq_sum_sdiff`, `inCorrelatedClass_of_hasBoundedHammingDiameter`,
  `pluckerComponent_eq_zero_of_hasBoundedHammingDiameter`,
  `inCorrelatedClass_of_exists_unitary_hasBoundedHammingDiameter`,
  `inCorrelatedClass_of_exists_singleParticleLift_hasBoundedHammingDiameter`.
* **Eqs. (14)–(15) & Dyson series**:
  `HasStrictHammingRadius`, `hasStrictHammingRadius_iff_hasHammingRadius`,
  `hasBoundedHammingDiameter_of_hasStrictHammingRadius`, `inCorrelatedClass_dysonTruncation`,
  `inCorrelatedClass_of_hasStrictHammingRadius`, `ciSubspace`, `finrank_ciSubspace`,
  `not_exists_unitary_hasStrictHammingRadius_of_twistedPurity_ne_zero`,
  `ciSubspace_eq_inf_hammingRadiusSubspace`, `finrank_ciSubspace_zero`, `finrank_ciSubspace_five`,
  `finrank_ciSubspace_eq_printed_of_odd`, `finrank_ciSubspace_two_one_two`,
  `finrank_ciSubspace_ne_printed_even`.
* **Appendix F (`\label{app:bound}`, Eqs. (61)–(66))**:
  `isHermitian_rdm`, `isHermitian_twistedRdm`, `dotProduct_mulVec_rdm`,
  `dotProduct_mulVec_rdm_star`, `dotProduct_mulVec_twistedRdm`, `posSemidef_rdm`,
  `posSemidef_twistedRdm`, `trace_conjTranspose_mul_self_re_le_sq_trace_re`,
  `trace_mul_self_re_le_sq_trace_re`, `norm_trace_conjTranspose_mul_le_sqrt`,
  `re_trace_conjTranspose_mul_le_sqrt`, `twistedPurity_le_sqrt_trace_conjTranspose_mul`,
  `twistedPurity_le_sqrt_trace_sq`, `rdm_diag_apply`, `twistedRdm_diag_apply`, `modeNumberProd`,
  `modeHoleOp`, `modeHoleProd`, `factorial_mul_trace_rdm_eq_sum_modeNumberProd`,
  `factorial_mul_trace_twistedRdm_eq_sum_modeHoleProd`, `trace_rdm`, `trace_twistedRdm`,
  `sum_modeNumberProd_eq_descFactorial`, `sum_modeNumberProd_succ`,
  `sum_modeHoleProd_eq_descFactorial`, `twistedPurity_le_choose_mul_choose_mul_normSq`,
  `twistedPurity_le_choose_mul_choose`.
* **Bell-like vs GHZ-like $(8, 4)$ states (lines 221–222)**: `eightFourBell`, `eightFourGHZ`,
  `isNParticleState_eightFourBell`, `fockNormSq_eightFourBell`, `twistedPurity_one_eightFourBell`,
  `hasBoundedHammingDiameter_three_eightFourBell`, `inCorrelatedClass_three_eightFourBell`,
  `not_inCorrelatedClass_one_eightFourBell`, `isNParticleState_eightFourGHZ`,
  `fockNormSq_eightFourGHZ`, `hasBoundedHammingDiameter_five_eightFourGHZ`,
  `inCorrelatedClass_five_eightFourGHZ`, `twistedPurity_three_eightFourGHZ`,
  `not_inCorrelatedClass_three_eightFourGHZ`,
  `not_hasBoundedHammingDiameter_three_singleParticleLift_eightFourGHZ`.

## Formalization Notes

* Eq. (15) (`\label{eq:dimension_counting}`, line 231): for $|S| = |S_0| = n$, $|S \triangle S_0|
  = 2r$ is even, so $2r < k$ requires $r \le \lfloor (k - 1) / 2 \rfloor$ rather than
  $r \le \lfloor k / 2 \rfloor$; both limits agree for odd $k$, while at $(l, n, k) = (2, 1, 2)$
  and $S_0 = \{0\}$ the true dimension is $1$ whereas the printed sum gives $2$.
-/

public section

namespace Papers.arxiv_2309_07956

open scoped BigOperators Matrix

/-! ### 1. Bounded Hamming diameter and inclusion in $\mathcal{G}_k$ -/

section BoundedHammingDiameter

/-- Bounded Hamming-diameter predicate on `FockSpace l`: every pair of basis configurations `S₁`
and `S₂` in the support of `v` satisfies `|S₁ ∆ S₂| < 2 * k`. -/
def HasBoundedHammingDiameter {l : ℕ} (k : ℕ) (v : FockSpace l) : Prop :=
  ∀ S₁ S₂ : Finset (Fin l), v S₁ ≠ 0 → v S₂ ≠ 0 → (symmDiff S₁ S₂).card < 2 * k

/-- Definitional formula for `HasBoundedHammingDiameter`. -/
theorem hasBoundedHammingDiameter_def {l : ℕ} (k : ℕ) (v : FockSpace l) :
    HasBoundedHammingDiameter k v =
      (∀ S₁ S₂ : Finset (Fin l), v S₁ ≠ 0 → v S₂ ≠ 0 → (symmDiff S₁ S₂).card < 2 * k) := by
  rfl

/-- Unfolding characterization of `HasBoundedHammingDiameter`. -/
@[simp, grind =] theorem hasBoundedHammingDiameter_iff {l : ℕ} (k : ℕ) (v : FockSpace l) :
    HasBoundedHammingDiameter k v ↔
      ∀ S₁ S₂ : Finset (Fin l), v S₁ ≠ 0 → v S₂ ≠ 0 → (symmDiff S₁ S₂).card < 2 * k :=
  Iff.rfl

/-- Equivalence between the integer Hamming-diameter bound `|S₁ ∆ S₂| < 2 * k` and the real
half-Hamming-distance inequality `(1 / 2 : ℝ) * |S₁ ∆ S₂| < k`. -/
theorem hasBoundedHammingDiameter_iff_real {l : ℕ} (k : ℕ) (v : FockSpace l) :
    HasBoundedHammingDiameter k v ↔
      ∀ S₁ S₂ : Finset (Fin l), v S₁ ≠ 0 → v S₂ ≠ 0 →
        (1 / 2 : ℝ) * ((symmDiff S₁ S₂).card : ℝ) < (k : ℝ) := by
  refine forall_congr' fun S₁ ↦ forall_congr' fun S₂ ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ ?_
  have hcast : ((symmDiff S₁ S₂).card < 2 * k) ↔
      (((symmDiff S₁ S₂).card : ℝ) < ((2 * k : ℕ) : ℝ)) := Nat.cast_lt.symm
  rw [hcast, Nat.cast_mul, Nat.cast_ofNat]
  constructor <;> intro h <;> linarith

/-- On an $n$-particle state, `HasBoundedHammingDiameter k v` is equivalent to the set-difference
bound `|S₁ \ S₂| < k` across all pairs `S₁, S₂` in the support of `v`. -/
theorem hasBoundedHammingDiameter_iff_card_sdiff {l k n : ℕ} {v : FockSpace l}
    (hv : IsNParticleState n v) :
    HasBoundedHammingDiameter k v ↔
      ∀ S₁ S₂ : Finset (Fin l), v S₁ ≠ 0 → v S₂ ≠ 0 → (S₁ \ S₂).card < k := by
  have hv' := (isNParticleState_iff n v).mp hv
  refine forall_congr' fun S₁ ↦ forall_congr' fun S₂ ↦ imp_congr_right fun h₁ ↦
    imp_congr_right fun h₂ ↦ ?_
  have hcard : S₁.card = S₂.card := (hv' S₁ h₁).trans (hv' S₂ h₂).symm
  rw [card_symmDiff_eq_two_mul_card_sdiff hcard]
  omega

/-- On an $n$-particle state, the real half-Hamming-distance inequality `(1 / 2) |S₁ ∆ S₂| < k`
is equivalent to `|S₁ \ S₂| < k`. -/
theorem half_card_symmDiff_lt_iff_card_sdiff_lt {l k n : ℕ} {v : FockSpace l}
    (hv : IsNParticleState n v) {S₁ S₂ : Finset (Fin l)} (h₁ : v S₁ ≠ 0) (h₂ : v S₂ ≠ 0) :
    (1 / 2 : ℝ) * ((symmDiff S₁ S₂).card : ℝ) < (k : ℝ) ↔ (S₁ \ S₂).card < k := by
  have hv' := (isNParticleState_iff n v).mp hv
  have hcard : S₁.card = S₂.card := (hv' S₁ h₁).trans (hv' S₂ h₂).symm
  rw [card_symmDiff_eq_two_mul_card_sdiff hcard, Nat.cast_mul, Nat.cast_ofNat]
  have hlt : (S₁ \ S₂).card < k ↔ ((S₁ \ S₂).card : ℝ) < (k : ℝ) := Nat.cast_lt.symm
  rw [hlt]
  constructor <;> intro h <;> linarith

/-- The zero state trivially satisfies `HasBoundedHammingDiameter k` for every `k`. -/
theorem hasBoundedHammingDiameter_zero_state {l : ℕ} (k : ℕ) :
    HasBoundedHammingDiameter k (0 : FockSpace l) :=
  fun _ _ h₁ _ ↦ False.elim (h₁ rfl)

/-- Every occupation basis state `fockBasis S` satisfies `HasBoundedHammingDiameter k` for
`0 < k`. -/
theorem hasBoundedHammingDiameter_fockBasis {l k : ℕ} (hk : 0 < k) (S : Finset (Fin l)) :
    HasBoundedHammingDiameter k (fockBasis S) := fun S₁ S₂ h₁ h₂ ↦ by
  simp only [fockBasis_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
    Decidable.not_not] at h₁ h₂
  subst h₁; subst h₂; simp; omega

/-- Monotonicity of `HasBoundedHammingDiameter` in `k`. -/
theorem HasBoundedHammingDiameter.mono {l k₁ k₂ : ℕ} {v : FockSpace l} (hk : k₁ ≤ k₂)
    (hv : HasBoundedHammingDiameter k₁ v) : HasBoundedHammingDiameter k₂ v :=
  fun S₁ S₂ h₁ h₂ ↦ lt_of_lt_of_le (hv S₁ S₂ h₁ h₂) (by omega)

/-- Closure of `HasBoundedHammingDiameter` under scalar multiplication. -/
theorem HasBoundedHammingDiameter.smul {l k : ℕ} {v : FockSpace l} (c : ℂ)
    (hv : HasBoundedHammingDiameter k v) : HasBoundedHammingDiameter k (c • v) :=
  fun S₁ S₂ h₁ h₂ ↦ hv S₁ S₂ (right_ne_zero_of_mul h₁) (right_ne_zero_of_mul h₂)

/-- Two-copy basis expansion of $\sum_{|R| = k} (\Psi_R \otimes \Psi^\dagger_R)(\ket{v} \otimes
\ket{v})$ restricted to $R \subseteq S_1 \setminus S_2$, since $\Psi_R \ket{S_1} = 0$ unless
$R \subseteq S_1$ and $\Psi^\dagger_R \ket{S_2} = 0$ unless $R \cap S_2 = \varnothing$. -/
theorem sum_monomials_twoCopyState_eq_sum_sdiff {l : ℕ} (k : ℕ) (v : FockSpace l) :
    (∑ R ∈ (Finset.univ : Finset (Fin l)).powersetCard k,
        tensorLiftOp (annihMonomial R) (createMonomial R)) (twoCopyState v v) =
      ∑ S₁ : Finset (Fin l), ∑ S₂ : Finset (Fin l), ∑ R ∈ (S₁ \ S₂).powersetCard k,
        (v S₁ * v S₂) •
          twoCopyState (annihMonomial R (fockBasis S₁)) (createMonomial R (fockBasis S₂)) := by
  have hexp : twoCopyState v v =
      ∑ S₁ : Finset (Fin l), ∑ S₂ : Finset (Fin l),
        (v S₁ * v S₂) • twoCopyState (fockBasis S₁) (fockBasis S₂) := by
    conv_lhs => rw [fockExpand v]
    rw [twoCopyState_sum_left]
    refine Finset.sum_congr rfl fun S₁ _ ↦ ?_
    rw [twoCopyState_sum_right]
    refine Finset.sum_congr rfl fun S₂ _ ↦ ?_
    rw [twoCopyState_smul_left, twoCopyState_smul_right, smul_smul]
  rw [LinearMap.sum_apply, hexp]
  simp_rw [map_sum, map_smul, tensorLiftOp_twoCopyState]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S₂ _ ↦ ?_
  have hsub : (S₁ \ S₂).powersetCard k =
      ((Finset.univ : Finset (Fin l)).powersetCard k).filter
        (fun R ↦ R ⊆ S₁ ∧ Disjoint S₂ R) := by
    ext R
    simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_univ, true_and,
      Finset.subset_sdiff, disjoint_comm]
    tauto
  rw [hsub, Finset.sum_filter]
  refine Finset.sum_congr rfl fun R _ ↦ ?_
  by_cases h : R ⊆ S₁ ∧ Disjoint S₂ R
  · simp [h]
  · rcases not_and_or.mp h with hRS₁ | hS₂R
    · simp [annihMonomial_fockBasis, hRS₁]
    · simp [createMonomial_fockBasis, hS₂R]

/-- All order-$k$ Plücker components vanish for any $n$-particle state obeying
`HasBoundedHammingDiameter k v`. -/
theorem pluckerComponent_eq_zero_of_hasBoundedHammingDiameter {l k n : ℕ} {v : FockSpace l}
    (hv : IsNParticleState n v) (hd : HasBoundedHammingDiameter k v)
    (A B : Finset (Fin l)) :
    pluckerComponent k v A B = 0 := by
  have hsdiff := (hasBoundedHammingDiameter_iff_card_sdiff hv).mp hd
  rw [pluckerComponent_def]
  refine Finset.sum_eq_zero fun R hR ↦ ?_
  have hcardR : R.card = k := (Finset.mem_powersetCard.mp hR).2
  by_cases hv₁ : v (A ∪ R) = 0
  · simp [hv₁]
  · by_cases hv₂ : v (B \ R) = 0
    · simp [hv₂]
    · have hsub : R ⊆ (A ∪ R) \ (B \ R) := fun x hx ↦
        Finset.mem_sdiff.mpr
          ⟨Finset.mem_union_right A hx, fun hxB ↦ (Finset.mem_sdiff.mp hxB).2 hx⟩
      have hle : k ≤ ((A ∪ R) \ (B \ R)).card := hcardR ▸ Finset.card_le_card hsub
      exact False.elim (Nat.not_lt.mpr hle (hsdiff (A ∪ R) (B \ R) hv₁ hv₂))

/-- Any $n$-particle state obeying `HasBoundedHammingDiameter k v` belongs to $\mathcal{G}_k$. -/
theorem inCorrelatedClass_of_hasBoundedHammingDiameter {l k n : ℕ} {v : FockSpace l}
    (hv : IsNParticleState n v) (hd : HasBoundedHammingDiameter k v) :
    InCorrelatedClass k n v :=
  (inCorrelatedClass_iff_pluckerComponent k n v).mpr
    ⟨hv, pluckerComponent_eq_zero_of_hasBoundedHammingDiameter hv hd⟩

/-- If an $n$-particle state `v` obeys `HasBoundedHammingDiameter k` after some single-particle
unitary basis rotation `U`, then `v` belongs to $\mathcal{G}_k$. -/
theorem inCorrelatedClass_of_exists_unitary_hasBoundedHammingDiameter {l k n : ℕ}
    {v : FockSpace l} (hv : IsNParticleState n v)
    (hU : ∃ U : Matrix.unitaryGroup (Fin l) ℂ,
      HasBoundedHammingDiameter k (singleParticleLift U.1 v)) :
    InCorrelatedClass k n v := by
  obtain ⟨U, hd⟩ := hU
  refine inCorrelatedClass_of_exists_singleParticleLift ⟨U⁻¹, singleParticleLift U.1 v, ?_, ?_⟩
  · exact inCorrelatedClass_of_hasBoundedHammingDiameter
      (isNParticleState_singleParticleLift U.1 hv) hd
  · exact (singleParticleLift_inv_apply U v).symm

/-- If `v = singleParticleLift U.1 w` for an $n$-particle state `w` obeying
`HasBoundedHammingDiameter k w`, then `v` belongs to $\mathcal{G}_k$. -/
theorem inCorrelatedClass_of_exists_singleParticleLift_hasBoundedHammingDiameter {l k n : ℕ}
    {v : FockSpace l}
    (h : ∃ (U : Matrix.unitaryGroup (Fin l) ℂ) (w : FockSpace l),
      IsNParticleState n w ∧ HasBoundedHammingDiameter k w ∧ v = singleParticleLift U.1 w) :
    InCorrelatedClass k n v := by
  obtain ⟨U, w, hw, hd, rfl⟩ := h
  exact inCorrelatedClass_of_exists_singleParticleLift
    ⟨U, w, inCorrelatedClass_of_hasBoundedHammingDiameter hw hd, rfl⟩

end BoundedHammingDiameter

/-! ### 2. Configuration-interaction (CI) states, Dyson series, and subspace dimension -/

section ConfigurationInteraction

/-- Configuration-interaction (CI) strict Hamming-radius predicate relative to a reference basis
configuration `S₀`: every configuration `S` in the support of `v` satisfies `|S ∆ S₀| < k`. -/
def HasStrictHammingRadius {l : ℕ} (S₀ : Finset (Fin l)) (k : ℕ) (v : FockSpace l) : Prop :=
  ∀ S : Finset (Fin l), v S ≠ 0 → (symmDiff S S₀).card < k

/-- Definitional formula for `HasStrictHammingRadius`. -/
theorem hasStrictHammingRadius_def {l : ℕ} (S₀ : Finset (Fin l)) (k : ℕ) (v : FockSpace l) :
    HasStrictHammingRadius S₀ k v =
      (∀ S : Finset (Fin l), v S ≠ 0 → (symmDiff S S₀).card < k) := by
  rfl

/-- Unfolding characterization of `HasStrictHammingRadius`. -/
@[simp, grind =] theorem hasStrictHammingRadius_iff {l : ℕ} (S₀ : Finset (Fin l)) (k : ℕ)
    (v : FockSpace l) :
    HasStrictHammingRadius S₀ k v ↔
      ∀ S : Finset (Fin l), v S ≠ 0 → (symmDiff S S₀).card < k :=
  Iff.rfl

/-- For `0 < k`, `HasStrictHammingRadius S₀ k v` is equivalent to `HasHammingRadius S₀ (k - 1) v`
(and hence membership in `hammingRadiusSubspace l S₀ (k - 1)`). -/
theorem hasStrictHammingRadius_iff_hasHammingRadius {l : ℕ} (S₀ : Finset (Fin l)) {k : ℕ}
    (hk : 0 < k) (v : FockSpace l) :
    HasStrictHammingRadius S₀ k v ↔ HasHammingRadius S₀ (k - 1) v := by
  simp only [hasStrictHammingRadius_iff, hasHammingRadius_iff]
  refine forall_congr' fun S ↦ imp_congr_right fun _ ↦ ?_
  omega

/-- At `k = 0`, only the zero state satisfies `HasStrictHammingRadius S₀ 0 v`. -/
theorem hasStrictHammingRadius_zero_iff {l : ℕ} (S₀ : Finset (Fin l)) (v : FockSpace l) :
    HasStrictHammingRadius S₀ 0 v ↔ v = 0 := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ by subst hv; intro _ h; exact False.elim (h rfl)⟩
  ext S; by_contra hne; exact Nat.not_lt_zero _ (hv S hne)

/-- The zero state satisfies `HasStrictHammingRadius S₀ k` for every `k`. -/
theorem hasStrictHammingRadius_zero_state {l : ℕ} (S₀ : Finset (Fin l)) (k : ℕ) :
    HasStrictHammingRadius S₀ k (0 : FockSpace l) :=
  fun _ h ↦ False.elim (h rfl)

/-- The reference Slater state `fockBasis S₀` satisfies `HasStrictHammingRadius S₀ k` whenever
`0 < k`. -/
theorem hasStrictHammingRadius_fockBasis {l : ℕ} (S₀ : Finset (Fin l)) {k : ℕ} (hk : 0 < k) :
    HasStrictHammingRadius S₀ k (fockBasis S₀) :=
  (hasStrictHammingRadius_iff_hasHammingRadius S₀ hk _).mpr
    (hasHammingRadius_mono (Nat.zero_le _) (hasHammingRadius_zero_fockBasis S₀))

/-- Closure of `HasStrictHammingRadius` under addition. -/
theorem hasStrictHammingRadius_add {l : ℕ} {S₀ : Finset (Fin l)} {k : ℕ} {u v : FockSpace l}
    (hu : HasStrictHammingRadius S₀ k u) (hv : HasStrictHammingRadius S₀ k v) :
    HasStrictHammingRadius S₀ k (u + v) := fun S hS ↦ by
  by_cases huS : u S = 0
  · refine hv S ?_; simpa [huS] using hS
  · exact hu S huS

/-- Closure of `HasStrictHammingRadius` under scalar multiplication. -/
theorem hasStrictHammingRadius_smul {l : ℕ} {S₀ : Finset (Fin l)} {k : ℕ} (c : ℂ)
    {v : FockSpace l} (hv : HasStrictHammingRadius S₀ k v) :
    HasStrictHammingRadius S₀ k (c • v) :=
  fun S hS ↦ hv S (right_ne_zero_of_mul hS)

/-- Monotonicity of `HasStrictHammingRadius` in `k`. -/
theorem HasStrictHammingRadius.mono {l : ℕ} {S₀ : Finset (Fin l)} {k₁ k₂ : ℕ} {v : FockSpace l}
    (hk : k₁ ≤ k₂) (hv : HasStrictHammingRadius S₀ k₁ v) :
    HasStrictHammingRadius S₀ k₂ v :=
  fun S hS ↦ lt_of_lt_of_le (hv S hS) hk

/-- Strict Hamming radius `< k` around a fixed reference configuration `S₀` implies bounded
pairwise Hamming diameter `< 2 * k`. -/
theorem hasBoundedHammingDiameter_of_hasStrictHammingRadius {l : ℕ} {S₀ : Finset (Fin l)} {k : ℕ}
    {v : FockSpace l} (hv : HasStrictHammingRadius S₀ k v) :
    HasBoundedHammingDiameter k v := fun S₁ S₂ h₁ h₂ ↦ by
  have htri := card_symmDiff_triangle S₁ S₀ S₂
  rw [symmDiff_comm S₀ S₂] at htri
  have hd₁ := hv S₁ h₁
  have hd₂ := hv S₂ h₂
  omega

/-- Every $n$-particle CI state with strict Hamming radius `< k` around `S₀` belongs to
$\mathcal{G}_k$. -/
theorem inCorrelatedClass_of_hasStrictHammingRadius {l k n : ℕ} {S₀ : Finset (Fin l)}
    {v : FockSpace l} (hv : IsNParticleState n v) (hr : HasStrictHammingRadius S₀ k v) :
    InCorrelatedClass k n v :=
  inCorrelatedClass_of_hasBoundedHammingDiameter hv
    (hasBoundedHammingDiameter_of_hasStrictHammingRadius hr)

/-- Any $n$-particle state reducible by a single-particle unitary rotation to a truncated CI state
of strict Hamming radius `< k` belongs to $\mathcal{G}_k$. -/
theorem inCorrelatedClass_of_exists_unitary_hasStrictHammingRadius {l k n : ℕ} {v : FockSpace l}
    (hv : IsNParticleState n v)
    (hCI : ∃ (U : Matrix.unitaryGroup (Fin l) ℂ) (S₀ : Finset (Fin l)),
      HasStrictHammingRadius S₀ k (singleParticleLift U.1 v)) :
    InCorrelatedClass k n v := by
  obtain ⟨U, S₀, hr⟩ := hCI
  exact inCorrelatedClass_of_exists_unitary_hasBoundedHammingDiameter hv
    ⟨U, hasBoundedHammingDiameter_of_hasStrictHammingRadius hr⟩

/-- Nonzero twisted purity $\omega_k(\ket{v}) \neq 0$ certifies that an $n$-particle state `v`
cannot be reduced to strict-radius-`k` CI form in any single-particle orbital basis. -/
theorem not_exists_unitary_hasStrictHammingRadius_of_twistedPurity_ne_zero {l k n : ℕ}
    {v : FockSpace l} (hv : IsNParticleState n v) (hω : twistedPurity k v ≠ 0) :
    ¬ ∃ (U : Matrix.unitaryGroup (Fin l) ℂ) (S₀ : Finset (Fin l)),
      HasStrictHammingRadius S₀ k (singleParticleLift U.1 v) := by
  intro hCI
  exact hω ((twistedPurity_eq_zero_iff hv).mpr
    (inCorrelatedClass_of_exists_unitary_hasStrictHammingRadius hv hCI))

/-- Every $r$-th order Dyson perturbation truncation around `fockBasis S₀` for a 4-fermion
interaction `W` satisfies `HasStrictHammingRadius S₀ (4 * r + 1)`. -/
theorem hasStrictHammingRadius_dysonTruncation {l : ℕ} (W : Fin l → Fin l → Fin l → Fin l → ℂ)
    (S₀ : Finset (Fin l)) (r : ℕ) (c : ℕ → ℂ) :
    HasStrictHammingRadius S₀ (4 * r + 1)
      (∑ r' ∈ Finset.range (r + 1),
        c r' • ((fourFermionInteraction l W ^ r') (fockBasis S₀))) :=
  fun _ hS ↦ card_symmDiff_lt_of_dysonTruncation W S₀ r c hS

/-- Every $r$-th order Dyson perturbation truncation around `fockBasis S₀` for a 4-fermion
interaction `W` belongs to the correlated class $\mathcal{G}_{4r+1}$. -/
theorem inCorrelatedClass_dysonTruncation {l : ℕ} (W : Fin l → Fin l → Fin l → Fin l → ℂ)
    (S₀ : Finset (Fin l)) (r : ℕ) (c : ℕ → ℂ) :
    InCorrelatedClass (4 * r + 1) S₀.card
      (∑ r' ∈ Finset.range (r + 1),
        c r' • ((fourFermionInteraction l W ^ r') (fockBasis S₀))) :=
  inCorrelatedClass_of_hasStrictHammingRadius
    (isNParticleState_dysonTruncation W S₀ r c)
    (hasStrictHammingRadius_dysonTruncation W S₀ r c)

/-- The $n$-particle configuration-interaction (CI) linear subspace around `S₀` with strict
Hamming-radius parameter `k`. -/
def ciSubspace {l : ℕ} (n : ℕ) (S₀ : Finset (Fin l)) (k : ℕ) : Submodule ℂ (FockSpace l) where
  carrier := {v | IsNParticleState n v ∧ HasStrictHammingRadius S₀ k v}
  add_mem' {_ _} hu hw :=
    ⟨mem_nParticleSubspace_iff.mp
      ((nParticleSubspace l n).add_mem (mem_nParticleSubspace_iff.mpr hu.1)
        (mem_nParticleSubspace_iff.mpr hw.1)),
     hasStrictHammingRadius_add hu.2 hw.2⟩
  zero_mem' :=
    ⟨mem_nParticleSubspace_iff.mp (nParticleSubspace l n).zero_mem,
     hasStrictHammingRadius_zero_state S₀ k⟩
  smul_mem' c {_} hu :=
    ⟨mem_nParticleSubspace_iff.mp
      ((nParticleSubspace l n).smul_mem c (mem_nParticleSubspace_iff.mpr hu.1)),
     hasStrictHammingRadius_smul c hu.2⟩

/-- Membership in `ciSubspace n S₀ k`. -/
@[simp, grind =] theorem mem_ciSubspace_iff {l n : ℕ} {S₀ : Finset (Fin l)} {k : ℕ}
    {v : FockSpace l} :
    v ∈ ciSubspace n S₀ k ↔ IsNParticleState n v ∧ HasStrictHammingRadius S₀ k v := by
  rfl

/-- For `0 < k`, `ciSubspace n S₀ k` is the intersection of `nParticleSubspace l n` and
`hammingRadiusSubspace l S₀ (k - 1)`. -/
theorem ciSubspace_eq_inf_hammingRadiusSubspace {l n : ℕ} (S₀ : Finset (Fin l)) {k : ℕ}
    (hk : 0 < k) :
    ciSubspace n S₀ k = nParticleSubspace l n ⊓ hammingRadiusSubspace l S₀ (k - 1) := by
  ext v
  rw [mem_ciSubspace_iff, Submodule.mem_inf, mem_nParticleSubspace_iff,
    mem_hammingRadiusSubspace_iff, hasStrictHammingRadius_iff_hasHammingRadius S₀ hk]

/-- Every state in `ciSubspace n S₀ k` belongs to $\mathcal{G}_k$. -/
theorem inCorrelatedClass_of_mem_ciSubspace {l n k : ℕ} {S₀ : Finset (Fin l)} {v : FockSpace l}
    (hv : v ∈ ciSubspace n S₀ k) : InCorrelatedClass k n v := by
  obtain ⟨h₁, h₂⟩ := mem_ciSubspace_iff.mp hv
  exact inCorrelatedClass_of_hasStrictHammingRadius h₁ h₂

private def ciConfigs {l : ℕ} (n : ℕ) (S₀ : Finset (Fin l)) (k : ℕ) : Finset (Finset (Fin l)) :=
  Finset.univ.filter (fun S ↦ S.card = n ∧ (symmDiff S S₀).card < k)

private def ciSubspaceEquivFun {l : ℕ} (n : ℕ) (S₀ : Finset (Fin l)) (k : ℕ) :
    ciSubspace n S₀ k ≃ₗ[ℂ] (ciConfigs n S₀ k → ℂ) where
  toFun v S := v.1 S.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f :=
    ⟨fun T ↦ if hT : T ∈ ciConfigs n S₀ k then f ⟨T, hT⟩ else 0, by
      rw [mem_ciSubspace_iff]
      refine ⟨(isNParticleState_iff n _).mpr fun T hT ↦ ?_, fun T hT ↦ ?_⟩
      · by_cases hm : T ∈ ciConfigs n S₀ k <;>
          [exact (Finset.mem_filter.mp hm).2.1; simp [hm] at hT]
      · by_cases hm : T ∈ ciConfigs n S₀ k <;>
          [exact (Finset.mem_filter.mp hm).2.2; simp [hm] at hT]⟩
  left_inv v := by
    obtain ⟨hv₁, hv₂⟩ := mem_ciSubspace_iff.mp v.2
    ext T
    by_cases hm : T ∈ ciConfigs n S₀ k
    · simp [hm]
    · simp only [hm, dite_false]; symm; by_contra hne
      exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ T,
        (isNParticleState_iff n v.1).mp hv₁ T hne, hv₂ T hne⟩)
  right_inv f := by ext ⟨T, hT⟩; simp [hT]

private lemma finrank_ciSubspace_eq_card_ciConfigs {l : ℕ} (n : ℕ) (S₀ : Finset (Fin l))
    (k : ℕ) :
    Module.finrank ℂ (ciSubspace n S₀ k) = (ciConfigs n S₀ k).card := by
  rw [(ciSubspaceEquivFun n S₀ k).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe]

private lemma card_filter_sdiff_eq_choose_mul_choose {l n : ℕ} {S₀ : Finset (Fin l)}
    (hS₀ : S₀.card = n) (r : ℕ) :
    (Finset.univ.filter (fun S : Finset (Fin l) ↦ S.card = n ∧ (S₀ \ S).card = r)).card =
      n.choose r * (l - n).choose r := by
  have hcompl : (S₀ᶜ).card = l - n := by rw [Finset.card_compl, Fintype.card_fin, hS₀]
  have hP : ∀ (P Q : Finset (Fin l)), P ⊆ S₀ → Disjoint S₀ Q → S₀ \ ((S₀ \ P) ∪ Q) = P := by
    intro P Q hPS₀ hd; ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨hxS₀, hn⟩ ↦ Decidable.byContradiction fun hxP ↦ hn (Or.inl ⟨hxS₀, hxP⟩),
      fun hxP ↦ ⟨hPS₀ hxP, by
        rintro (⟨_, hnp⟩ | hxQ)
        · exact hnp hxP
        · exact Finset.disjoint_left.mp hd (hPS₀ hxP) hxQ⟩⟩
  have hQ : ∀ (P Q : Finset (Fin l)), Disjoint S₀ Q → ((S₀ \ P) ∪ Q) \ S₀ = Q := by
    intro P Q hd; ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨h, hxS₀⟩ ↦ h.resolve_left fun hx ↦ hxS₀ hx.1,
      fun hxQ ↦ ⟨Or.inr hxQ, fun hxS₀ ↦ Finset.disjoint_left.mp hd hxS₀ hxQ⟩⟩
  have hbij :
      (Finset.univ.filter (fun S : Finset (Fin l) ↦ S.card = n ∧ (S₀ \ S).card = r)).card =
        (S₀.powersetCard r ×ˢ (S₀ᶜ).powersetCard r).card := by
    symm
    refine Finset.card_bij (fun p _ ↦ (S₀ \ p.1) ∪ p.2) ?_ ?_ ?_
    · rintro ⟨P, Q⟩ hp
      simp only [Finset.mem_product, Finset.mem_powersetCard] at hp
      rcases hp with ⟨⟨hPS₀, hPcard⟩, ⟨hQc, hQcard⟩⟩
      have hdisjS₀Q : Disjoint S₀ Q := Finset.subset_compl_iff_disjoint_left.mp hQc
      have hdisj : Disjoint (S₀ \ P) Q := Disjoint.mono_left Finset.sdiff_subset hdisjS₀Q
      have hcard_le : r ≤ n := hPcard ▸ hS₀ ▸ Finset.card_le_card hPS₀
      have hcard_u : ((S₀ \ P) ∪ Q).card = n := by
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hPS₀, hS₀, hPcard,
          hQcard]; omega
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hcard_u, by rw [hP P Q hPS₀ hdisjS₀Q, hPcard]⟩
    · rintro ⟨P₁, Q₁⟩ hp₁ ⟨P₂, Q₂⟩ hp₂ heq
      simp only [Finset.mem_product, Finset.mem_powersetCard] at hp₁ hp₂
      have hd₁ : Disjoint S₀ Q₁ := Finset.subset_compl_iff_disjoint_left.mp hp₁.2.1
      have hd₂ : Disjoint S₀ Q₂ := Finset.subset_compl_iff_disjoint_left.mp hp₂.2.1
      refine Prod.ext ?_ ?_
      · rw [← hP P₁ Q₁ hp₁.1.1 hd₁, ← hP P₂ Q₂ hp₂.1.1 hd₂, heq]
      · rw [← hQ P₁ Q₁ hd₁, ← hQ P₂ Q₂ hd₂, heq]
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      rcases hS with ⟨hScard, hPcard⟩
      have hQcard : (S \ S₀).card = r := by
        have h1 := Finset.card_sdiff_add_card_inter S S₀
        have h2 := Finset.card_sdiff_add_card_inter S₀ S
        rw [Finset.inter_comm] at h2; omega
      refine ⟨(S₀ \ S, S \ S₀), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_powersetCard]
        exact ⟨⟨Finset.sdiff_subset, hPcard⟩,
          ⟨fun x hx ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2, hQcard⟩⟩
      · ext x; simp only [Finset.mem_union, Finset.mem_sdiff]
        by_cases hxS₀ : x ∈ S₀ <;> by_cases hxS : x ∈ S <;> simp [hxS₀, hxS]
  rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hS₀, hcompl]

/-- Exact dimension of the $n$-particle CI subspace around an $n$-particle reference configuration
`S₀` for `0 < k`:
$$\dim_{\mathbb{C}} \mathrm{CI}(n, S_0, k) =
  \sum_{r = 0}^{\lfloor (k - 1) / 2 \rfloor} \binom{n}{r} \binom{l - n}{r}.$$ -/
theorem finrank_ciSubspace {l n : ℕ} {S₀ : Finset (Fin l)} (hS₀ : S₀.card = n) {k : ℕ}
    (hk : 0 < k) :
    Module.finrank ℂ (ciSubspace n S₀ k) =
      ∑ r ∈ Finset.range ((k - 1) / 2 + 1), n.choose r * (l - n).choose r := by
  rw [finrank_ciSubspace_eq_card_ciConfigs]
  let fiber := fun r ↦
    Finset.univ.filter (fun S : Finset (Fin l) ↦ S.card = n ∧ (S₀ \ S).card = r)
  have hpart : ciConfigs n S₀ k = (Finset.range ((k - 1) / 2 + 1)).biUnion fiber := by
    ext S
    simp only [ciConfigs, fiber, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨hScard, hlt⟩
      have hsymm : (symmDiff S S₀).card = 2 * (S₀ \ S).card := by
        rw [symmDiff_comm, card_symmDiff_eq_two_mul_card_sdiff (hS₀.trans hScard.symm)]
      exact ⟨(S₀ \ S).card, by omega, hScard, rfl⟩
    · rintro ⟨r, hr, hScard, hsdiff⟩
      refine ⟨hScard, ?_⟩
      rw [symmDiff_comm, card_symmDiff_eq_two_mul_card_sdiff (hS₀.trans hScard.symm), hsdiff]
      omega
  have hdisj :
      ((Finset.range ((k - 1) / 2 + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint fiber := by
    intro r₁ _ r₂ _ hne
    change Disjoint (fiber r₁) (fiber r₂)
    rw [Finset.disjoint_left]
    intro S h₁ h₂
    exact hne (((Finset.mem_filter.mp h₁).2.2).symm.trans (Finset.mem_filter.mp h₂).2.2)
  rw [hpart, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun r _ ↦ card_filter_sdiff_eq_choose_mul_choose hS₀ r

/-- At `k = 0`, the CI subspace is trivial and has dimension `0`. -/
@[simp] theorem finrank_ciSubspace_zero {l n : ℕ} (S₀ : Finset (Fin l)) :
    Module.finrank ℂ (ciSubspace n S₀ 0) = 0 := by
  rw [finrank_ciSubspace_eq_card_ciConfigs]
  have hempty : ciConfigs n S₀ 0 = ∅ := by ext S; simp [ciConfigs]
  rw [hempty, Finset.card_empty]

/-- For every odd `k`, `(k - 1) / 2 = k / 2`, so the exact CI subspace dimension agrees with the
sum up to `k / 2`. -/
theorem finrank_ciSubspace_eq_printed_of_odd {l n : ℕ} {S₀ : Finset (Fin l)} (hS₀ : S₀.card = n)
    {k : ℕ} (hk : Odd k) :
    Module.finrank ℂ (ciSubspace n S₀ k) =
      ∑ r ∈ Finset.range (k / 2 + 1), n.choose r * (l - n).choose r := by
  rcases hk with ⟨m, rfl⟩
  rw [finrank_ciSubspace hS₀ (by omega)]
  have heq : (2 * m + 1 - 1) / 2 = (2 * m + 1) / 2 := by omega
  rw [heq]

/-- Dimension of the CISD (`k = 5`, singles-and-doubles) subspace around an $n$-particle Slater
determinant `S₀`: `1 + n * (l - n) + n.choose 2 * (l - n).choose 2`. -/
theorem finrank_ciSubspace_five {l n : ℕ} {S₀ : Finset (Fin l)} (hS₀ : S₀.card = n) :
    Module.finrank ℂ (ciSubspace n S₀ 5) =
      1 + n * (l - n) + n.choose 2 * (l - n).choose 2 := by
  rw [finrank_ciSubspace hS₀ (by decide)]
  simp [Finset.sum_range_succ, add_assoc]

/-- For $(l, n) = (2, 1)$, $S_0 = \{0\}$, and even $k = 2$, the CI subspace has dimension `1`
(spanned solely by `fockBasis {0}`). -/
theorem finrank_ciSubspace_two_one_two :
    Module.finrank ℂ (ciSubspace 1 ({0} : Finset (Fin 2)) 2) = 1 := by
  rw [finrank_ciSubspace (by decide) (by decide)]; decide

/-- Counterexample for even $k$: at $(l, n, k) = (2, 1, 2)$ with $S_0 = \{0\}$, the true CI
subspace dimension is `1`, whereas summing up to `2 / 2 = 1` yields `2`. -/
theorem finrank_ciSubspace_ne_printed_even :
    Module.finrank ℂ (ciSubspace 1 ({0} : Finset (Fin 2)) 2) ≠
      ∑ r ∈ Finset.range (2 / 2 + 1), (1 : ℕ).choose r * (2 - 1).choose r := by
  rw [finrank_ciSubspace_two_one_two]; decide

end ConfigurationInteraction

/-! ### 3. Positivity, trace identities, and Cauchy–Schwarz bound on $\omega_k$ -/

section TwistedPurityUpperBound

open scoped ComplexOrder

/-- Hermiticity of the order-$k$ reduced density matrix $\rho_k(\ket{v})$. -/
theorem isHermitian_rdm {l : ℕ} (k : ℕ) (v : FockSpace l) : (rdm k v).IsHermitian := by
  ext P Q; rw [Matrix.conjTranspose_apply, star_rdm_apply]

/-- Hermiticity of the twisted order-$k$ reduced density matrix $\tilde{\rho}_k(\ket{v})$. -/
theorem isHermitian_twistedRdm {l : ℕ} (k : ℕ) (v : FockSpace l) :
    (twistedRdm k v).IsHermitian := by
  ext P Q; rw [Matrix.conjTranspose_apply, star_twistedRdm_apply]

/-- Quadratic form of `rdm k v` evaluated at `x`:
`star x ⬝ᵥ (rdm k v *ᵥ x) = fockNormSq (∑ P, star (x P) • annihMonomial P.1 v)`. -/
theorem dotProduct_mulVec_rdm {l : ℕ} (k : ℕ) (v : FockSpace l)
    (x : {P : Finset (Fin l) // P.card = k} → ℂ) :
    star x ⬝ᵥ (rdm k v *ᵥ x) =
      (fockNormSq (∑ P : {P : Finset (Fin l) // P.card = k},
        star (x P) • annihMonomial P.1 v) : ℂ) := by
  rw [← fockInner_self_eq_fockNormSq, fockInner_sum_left]
  simp_rw [fockInner_sum_right, fockInner_smul_left, fockInner_smul_right, star_star]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum,
    rdm_eq_fockInner_annihMonomial]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun P _ ↦ Finset.sum_congr rfl fun Q _ ↦ by ring

/-- Quadratic form of `rdm k v` evaluated at `star x`:
`x ⬝ᵥ (rdm k v *ᵥ star x) = fockNormSq (∑ P, x P • annihMonomial P.1 v)`. -/
theorem dotProduct_mulVec_rdm_star {l : ℕ} (k : ℕ) (v : FockSpace l)
    (x : {P : Finset (Fin l) // P.card = k} → ℂ) :
    x ⬝ᵥ (rdm k v *ᵥ star x) =
      (fockNormSq (∑ P : {P : Finset (Fin l) // P.card = k},
        x P • annihMonomial P.1 v) : ℂ) := by
  simpa using dotProduct_mulVec_rdm k v (star x)

/-- Quadratic form of `twistedRdm k v` evaluated at `x`:
`star x ⬝ᵥ (twistedRdm k v *ᵥ x) = fockNormSq (∑ P, x P • createMonomial P.1 v)`. -/
theorem dotProduct_mulVec_twistedRdm {l : ℕ} (k : ℕ) (v : FockSpace l)
    (x : {P : Finset (Fin l) // P.card = k} → ℂ) :
    star x ⬝ᵥ (twistedRdm k v *ᵥ x) =
      (fockNormSq (∑ P : {P : Finset (Fin l) // P.card = k},
        x P • createMonomial P.1 v) : ℂ) := by
  rw [← fockInner_self_eq_fockNormSq, fockInner_sum_left]
  simp_rw [fockInner_sum_right, fockInner_smul_left, fockInner_smul_right]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum,
    twistedRdm_eq_fockInner_createMonomial]
  exact Finset.sum_congr rfl fun Q _ ↦ Finset.sum_congr rfl fun P _ ↦ by ring

/-- Positive semidefiniteness of the order-$k$ reduced density matrix $\rho_k(\ket{v})$. -/
theorem posSemidef_rdm {l : ℕ} (k : ℕ) (v : FockSpace l) : (rdm k v).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_rdm k v) fun x ↦ ?_
  rw [dotProduct_mulVec_rdm]
  exact Complex.zero_le_real.mpr (fockNormSq_nonneg _)

/-- Positive semidefiniteness of the twisted order-$k$ reduced density matrix
$\tilde{\rho}_k(\ket{v})$. -/
theorem posSemidef_twistedRdm {l : ℕ} (k : ℕ) (v : FockSpace l) :
    (twistedRdm k v).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_twistedRdm k v) fun x ↦ ?_
  rw [dotProduct_mulVec_twistedRdm]
  exact Complex.zero_le_real.mpr (fockNormSq_nonneg _)

private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i ^ 2) ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hih := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- For any positive semidefinite complex matrix `M`, $\mathrm{Re}\,\mathrm{Tr}(M^\dagger M) \le
(\mathrm{Re}\,\mathrm{Tr}\,M)^2$. -/
theorem trace_conjTranspose_mul_self_re_le_sq_trace_re {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) :
    (Mᴴ * M).trace.re ≤ (M.trace.re) ^ 2 := by
  classical
  have hHerm : M.IsHermitian := hM.isHermitian
  let U := hHerm.eigenvectorUnitary
  let d : ι → ℝ := hHerm.eigenvalues
  have hd_nonneg : ∀ i : ι, 0 ≤ d i := hM.eigenvalues_nonneg
  have htr : M.trace.re = ∑ i : ι, d i := by
    rw [hHerm.trace_eq_sum_eigenvalues, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Complex.ofReal_re (d i)
  have hM_spec : M = U.1 * Matrix.diagonal (fun i ↦ (d i : ℂ)) * star U.1 := by
    simpa [Unitary.conjStarAlgAut_apply, d, Function.comp_def, Matrix.mul_assoc] using
      hHerm.spectral_theorem
  have hU_unit : star U.1 * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have hMM : (Mᴴ * M).trace = ∑ i : ι, ((d i ^ 2 : ℝ) : ℂ) := by
    rw [hHerm.eq]
    calc (M * M).trace
        = ((U.1 * Matrix.diagonal (fun i ↦ (d i : ℂ)) * star U.1) *
            (U.1 * Matrix.diagonal (fun i ↦ (d i : ℂ)) * star U.1)).trace := by
          rw [← hM_spec]
      _ = (U.1 * (Matrix.diagonal (fun i ↦ (d i : ℂ)) * (star U.1 * U.1) *
            Matrix.diagonal (fun i ↦ (d i : ℂ))) * star U.1).trace := by
          simp only [Matrix.mul_assoc]
      _ = (star U.1 * (U.1 * (Matrix.diagonal (fun i ↦ (d i : ℂ)) *
            Matrix.diagonal (fun i ↦ (d i : ℂ))))).trace := by
          rw [hU_unit, Matrix.mul_one, Matrix.trace_mul_cycle, Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun i ↦ (d i : ℂ) * (d i : ℂ))).trace := by
          rw [← Matrix.mul_assoc (star U.1) U.1, hU_unit, Matrix.one_mul,
            Matrix.diagonal_mul_diagonal]
      _ = ∑ i : ι, ((d i ^ 2 : ℝ) : ℂ) := by
          rw [Matrix.trace_diagonal]
          exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
  have hMM_re : (Mᴴ * M).trace.re = ∑ i : ι, d i ^ 2 := by
    rw [hMM, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Complex.ofReal_re _
  rw [hMM_re, htr]
  exact sum_sq_le_sq_sum Finset.univ d fun i _ ↦ hd_nonneg i

/-- Equivalent Hermitian-square form $\mathrm{Re}\,\mathrm{Tr}(M^2) \le
(\mathrm{Re}\,\mathrm{Tr}\,M)^2$ for positive semidefinite `M`. -/
theorem trace_mul_self_re_le_sq_trace_re {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ}
    (hM : M.PosSemidef) :
    (M * M).trace.re ≤ (M.trace.re) ^ 2 := by
  simpa [hM.isHermitian.eq] using trace_conjTranspose_mul_self_re_le_sq_trace_re hM

private lemma trace_conjTranspose_mul_self_re {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) :
    (Aᴴ * A).trace.re = ∑ p : m × n, ‖A p.1 p.2‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma trace_conjTranspose_mul_self_re_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) :
    0 ≤ (Aᴴ * A).trace.re := by
  rw [trace_conjTranspose_mul_self_re]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Hilbert–Schmidt Cauchy–Schwarz inequality $|\mathrm{Tr}(A^\dagger B)| \le
\sqrt{\mathrm{Tr}(A^\dagger A)\,\mathrm{Tr}(B^\dagger B)}$. -/
theorem norm_trace_conjTranspose_mul_le_sqrt {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℂ) :
    ‖(Aᴴ * B).trace‖ ≤ Real.sqrt ((Aᴴ * A).trace.re * (Bᴴ * B).trace.re) := by
  have htr : (Aᴴ * B).trace = ∑ p : m × n, star (A p.1 p.2) * B p.1 p.2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
  have hnorm : ‖(Aᴴ * B).trace‖ ≤ ∑ p : m × n, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ := by
    rw [htr]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    rw [norm_mul, norm_star]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (m × n))
    (fun p ↦ ‖A p.1 p.2‖) (fun p ↦ ‖B p.1 p.2‖)
  rw [← trace_conjTranspose_mul_self_re A, ← trace_conjTranspose_mul_self_re B] at hcs
  have hsum_nonneg : 0 ≤ ∑ p : m × n, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ :=
    Finset.sum_nonneg fun p _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  calc ‖(Aᴴ * B).trace‖
      ≤ ∑ p : m × n, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ := hnorm
    _ = Real.sqrt ((∑ p : m × n, ‖A p.1 p.2‖ * ‖B p.1 p.2‖) ^ 2) :=
        (Real.sqrt_sq hsum_nonneg).symm
    _ ≤ Real.sqrt ((Aᴴ * A).trace.re * (Bᴴ * B).trace.re) := Real.sqrt_le_sqrt hcs

/-- Real-part Hilbert–Schmidt Cauchy–Schwarz inequality
$\mathrm{Re}\,\mathrm{Tr}(A^\dagger B) \le
\sqrt{\mathrm{Re}\,\mathrm{Tr}(A^\dagger A)\,\mathrm{Re}\,\mathrm{Tr}(B^\dagger B)}$. -/
theorem re_trace_conjTranspose_mul_le_sqrt {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℂ) :
    (Aᴴ * B).trace.re ≤ Real.sqrt ((Aᴴ * A).trace.re * (Bᴴ * B).trace.re) :=
  (Complex.re_le_norm _).trans (norm_trace_conjTranspose_mul_le_sqrt A B)

/-- Hilbert–Schmidt Cauchy–Schwarz bound on the order-$k$ twisted purity:
$$\omega_k(\ket{v}) \le
  \sqrt{\mathrm{Re}\,\mathrm{Tr}(\tilde{\rho}_k^\dagger \tilde{\rho}_k)\,
        \mathrm{Re}\,\mathrm{Tr}(\rho_k^\dagger \rho_k)}.$$ -/
theorem twistedPurity_le_sqrt_trace_conjTranspose_mul {l : ℕ} (k : ℕ) (v : FockSpace l) :
    twistedPurity k v ≤
      Real.sqrt
        (((twistedRdm k v)ᴴ * twistedRdm k v).trace.re * ((rdm k v)ᴴ * rdm k v).trace.re) := by
  have heq : twistedPurity k v = ((twistedRdm k v)ᴴ * rdm k v).trace.re := by
    rw [twistedPurity_eq_re_trace_rdm_mul_twistedRdm, Matrix.trace_mul_comm,
      (isHermitian_twistedRdm k v).eq]
  rw [heq]
  exact re_trace_conjTranspose_mul_le_sqrt (twistedRdm k v) (rdm k v)

/-- Equivalent Hermitian-square Cauchy–Schwarz bound
$\omega_k(\ket{v}) \le \sqrt{\mathrm{Re}\,\mathrm{Tr}(\tilde{\rho}_k^2)\,
\mathrm{Re}\,\mathrm{Tr}(\rho_k^2)}$. -/
theorem twistedPurity_le_sqrt_trace_sq {l : ℕ} (k : ℕ) (v : FockSpace l) :
    twistedPurity k v ≤
      Real.sqrt
        ((twistedRdm k v * twistedRdm k v).trace.re * (rdm k v * rdm k v).trace.re) := by
  simpa [(isHermitian_twistedRdm k v).eq, (isHermitian_rdm k v).eq] using
    twistedPurity_le_sqrt_trace_conjTranspose_mul k v

/-- Diagonal matrix elements of `rdm k v` sum squared amplitudes over configurations containing
`P`: $\rho_k^{P, P} = \sum_{P \subseteq S} |v(S)|^2$. -/
theorem rdm_diag_apply {l : ℕ} (k : ℕ) (v : FockSpace l)
    (P : {P : Finset (Fin l) // P.card = k}) :
    rdm k v P P =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin l))).filter (P.1 ⊆ ·),
        (Complex.normSq (v S) : ℂ) := by
  rw [rdm_eq_fockInner_annihMonomial, fockInner_self_eq_fockNormSq, fockNormSq_def,
    Complex.ofReal_sum]
  have hterm : ∀ T : Finset (Fin l),
      (Complex.normSq (annihMonomial P.1 v T) : ℂ) =
        if Disjoint T P.1 then (Complex.normSq (v (T ∪ P.1)) : ℂ) else 0 := fun T ↦ by
    rw [annihMonomial_apply]
    by_cases hTP : Disjoint T P.1
    · simp only [hTP, ↓reduceIte, map_mul]
      have hss : Complex.normSq (shuffleSign T P.1 : ℂ) = 1 := by
        rw [Complex.normSq_intCast]
        exact_mod_cast shuffleSign_mul_self T P.1
      rw [hss, Complex.ofReal_mul, Complex.ofReal_one, one_mul]
    · simp [hTP]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun T _ ↦ T ∪ P.1)
    (fun T _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_right⟩)
    (fun T₁ h₁ T₂ h₂ heq ↦ by
      rw [← Finset.union_sdiff_cancel_right (Finset.mem_filter.mp h₁).2, heq,
        Finset.union_sdiff_cancel_right (Finset.mem_filter.mp h₂).2])
    (fun S hS ↦
      ⟨S \ P.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.sdiff_disjoint⟩,
        Finset.sdiff_union_of_subset (Finset.mem_filter.mp hS).2⟩)
    fun _ _ ↦ rfl

/-- Diagonal matrix elements of `twistedRdm k v` sum squared amplitudes over configurations
disjoint from `P`: $\tilde{\rho}_k^{P, P} = \sum_{S \cap P = \varnothing} |v(S)|^2$. -/
theorem twistedRdm_diag_apply {l : ℕ} (k : ℕ) (v : FockSpace l)
    (P : {P : Finset (Fin l) // P.card = k}) :
    twistedRdm k v P P =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin l))).filter (Disjoint · P.1),
        (Complex.normSq (v S) : ℂ) := by
  rw [twistedRdm_eq_fockInner_createMonomial, fockInner_self_eq_fockNormSq, fockNormSq_def,
    Complex.ofReal_sum]
  have hterm : ∀ T : Finset (Fin l),
      (Complex.normSq (createMonomial P.1 v T) : ℂ) =
        if P.1 ⊆ T then (Complex.normSq (v (T \ P.1)) : ℂ) else 0 := fun T ↦ by
    rw [createMonomial_apply]
    by_cases hPT : P.1 ⊆ T
    · simp only [hPT, ↓reduceIte, map_mul]
      have hss : Complex.normSq (shuffleSign (T \ P.1) P.1 : ℂ) = 1 := by
        rw [Complex.normSq_intCast]
        exact_mod_cast shuffleSign_mul_self (T \ P.1) P.1
      rw [hss, Complex.ofReal_mul, Complex.ofReal_one, one_mul]
    · simp [hPT]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun T _ ↦ T \ P.1)
    (fun T _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.sdiff_disjoint⟩)
    (fun T₁ h₁ T₂ h₂ heq ↦ by
      rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp h₁).2, heq,
        Finset.sdiff_union_of_subset (Finset.mem_filter.mp h₂).2])
    (fun S hS ↦
      ⟨S ∪ P.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_right⟩,
        Finset.union_sdiff_cancel_right (Finset.mem_filter.mp hS).2⟩)
    fun _ _ ↦ rfl

private lemma foldr_diagOp_apply {l : ℕ} {T : Fin l → FockSpace l →ₗ[ℂ] FockSpace l}
    {P : Fin l → Finset (Fin l) → Prop} [∀ j S, Decidable (P j S)]
    (hT : ∀ j v S, T j v S = if P j S then v S else 0) {k : ℕ} (f : Fin k → Fin l)
    (v : FockSpace l) (S : Finset (Fin l)) :
    ((List.ofFn f).map T).foldr LinearMap.comp LinearMap.id v S =
      if ∀ a : Fin k, P (f a) S then v S else 0 := by
  suffices hlist : ∀ L : List (Fin l),
      ((L.map T).foldr LinearMap.comp LinearMap.id) v S =
        if ∀ j ∈ L, P j S then v S else 0 by
    rw [hlist (List.ofFn f)]
    have hiff : (∀ j ∈ List.ofFn f, P j S) ↔ ∀ a : Fin k, P (f a) S := by simp [List.mem_ofFn]
    exact ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)
  intro L; induction L with
  | nil => simp
  | cons j L ih =>
    simp only [List.map_cons, List.foldr_cons, LinearMap.comp_apply, hT, ih, List.mem_cons,
      forall_eq_or_imp]
    by_cases hj : P j S <;> by_cases hL : ∀ x ∈ L, P x S <;> simp [hj, hL]

/-- Product of single-mode occupation number operators $n_{f(0)} \cdots n_{f(k-1)}$ along an
ordered tuple `f : Fin k → Fin l`. -/
def modeNumberProd {l k : ℕ} (f : Fin k → Fin l) : FockSpace l →ₗ[ℂ] FockSpace l :=
  ((List.ofFn f).map modeNumberOp).foldr LinearMap.comp LinearMap.id

/-- Definitional formula for `modeNumberProd`. -/
theorem modeNumberProd_def {l k : ℕ} (f : Fin k → Fin l) :
    modeNumberProd f = ((List.ofFn f).map modeNumberOp).foldr LinearMap.comp LinearMap.id := by
  rfl

/-- Evaluation of `modeNumberProd f` in the occupation basis. -/
@[simp] theorem modeNumberProd_apply {l k : ℕ} (f : Fin k → Fin l) (v : FockSpace l)
    (S : Finset (Fin l)) :
    modeNumberProd f v S = if ∀ a : Fin k, f a ∈ S then v S else 0 :=
  foldr_diagOp_apply (fun j w T ↦ modeNumberOp_apply j w T) f v S

/-- Single-mode hole-number operator $1 - n_j = \psi_j \psi^\dagger_j$. -/
def modeHoleOp {l : ℕ} (j : Fin l) : FockSpace l →ₗ[ℂ] FockSpace l :=
  LinearMap.id - modeNumberOp j

/-- Definitional formula for `modeHoleOp`. -/
theorem modeHoleOp_def {l : ℕ} (j : Fin l) :
    modeHoleOp j = LinearMap.id - modeNumberOp j := by rfl

/-- Evaluation of `modeHoleOp j` in the occupation basis. -/
@[simp] theorem modeHoleOp_apply {l : ℕ} (j : Fin l) (v : FockSpace l) (S : Finset (Fin l)) :
    modeHoleOp j v S = if j ∉ S then v S else 0 := by
  rw [modeHoleOp_def, LinearMap.sub_apply, LinearMap.id_apply, Pi.sub_apply, modeNumberOp_apply]
  by_cases hj : j ∈ S <;> simp [hj]

/-- Product of single-mode hole-number operators $(1 - n_{f(0)}) \cdots (1 - n_{f(k-1)})$ along an
ordered tuple `f : Fin k → Fin l`. -/
def modeHoleProd {l k : ℕ} (f : Fin k → Fin l) : FockSpace l →ₗ[ℂ] FockSpace l :=
  ((List.ofFn f).map modeHoleOp).foldr LinearMap.comp LinearMap.id

/-- Definitional formula for `modeHoleProd`. -/
theorem modeHoleProd_def {l k : ℕ} (f : Fin k → Fin l) :
    modeHoleProd f = ((List.ofFn f).map modeHoleOp).foldr LinearMap.comp LinearMap.id := by rfl

/-- Evaluation of `modeHoleProd f` in the occupation basis. -/
@[simp] theorem modeHoleProd_apply {l k : ℕ} (f : Fin k → Fin l) (v : FockSpace l)
    (S : Finset (Fin l)) :
    modeHoleProd f v S = if ∀ a : Fin k, f a ∉ S then v S else 0 :=
  foldr_diagOp_apply (fun j w T ↦ modeHoleOp_apply j w T) f v S

private lemma card_inj_into_finset {l k : ℕ} (S : Finset (Fin l)) :
    ((Finset.univ.filter (fun f : Fin k → Fin l ↦
      Function.Injective f ∧ ∀ a : Fin k, f a ∈ S))).card = S.card.descFactorial k := by
  have hbij :
      ((Finset.univ.filter (fun f : Fin k → Fin l ↦
        Function.Injective f ∧ ∀ a : Fin k, f a ∈ S))).card = Fintype.card (Fin k ↪ S) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun f hf ↦
        ⟨fun a ↦ ⟨f a, (Finset.mem_filter.mp hf).2.2 a⟩,
          fun a₁ a₂ heq ↦ (Finset.mem_filter.mp hf).2.1 (congrArg Subtype.val heq)⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ heq ↦ funext fun a ↦ congrArg Subtype.val (DFunLike.congr_fun heq a))
      fun e _ ↦
        ⟨fun a ↦ (e a).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨fun a₁ a₂ h ↦ e.injective (Subtype.ext h), fun a ↦ (e a).2⟩⟩,
          DFunLike.ext _ _ fun _ ↦ Subtype.ext rfl⟩
  rw [hbij, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe]

private lemma trace_rdm_eq_sum_choose {l : ℕ} (k : ℕ) (v : FockSpace l) :
    (rdm k v).trace =
      ∑ S : Finset (Fin l), (S.card.choose k : ℂ) * (Complex.normSq (v S) : ℂ) := by
  let subP (S : Finset (Fin l)) :=
    (Finset.univ : Finset {P : Finset (Fin l) // P.card = k}).filter (fun P ↦ P.1 ⊆ S)
  simp only [Matrix.trace, Matrix.diag_apply, rdm_diag_apply]
  have hswap :
      (∑ P : {P : Finset (Fin l) // P.card = k},
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin l))).filter (P.1 ⊆ ·),
          (Complex.normSq (v S) : ℂ)) =
      ∑ S : Finset (Fin l), ∑ _P ∈ subP S, (Complex.normSq (v S) : ℂ) := by
    simp_rw [subP, Finset.sum_filter]
    exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : (subP S).card = (S.powersetCard k).card :=
    Finset.card_bij (fun P _ ↦ P.1)
      (fun P hP ↦ Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hP).2, P.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      fun R hR ↦
        ⟨⟨R, (Finset.mem_powersetCard.mp hR).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_powersetCard.mp hR).1⟩, rfl⟩
  rw [hcard, Finset.card_powersetCard]

private lemma trace_twistedRdm_eq_sum_choose {l : ℕ} (k : ℕ) (v : FockSpace l) :
    (twistedRdm k v).trace =
      ∑ S : Finset (Fin l), ((l - S.card).choose k : ℂ) * (Complex.normSq (v S) : ℂ) := by
  let disjP (S : Finset (Fin l)) :=
    (Finset.univ : Finset {P : Finset (Fin l) // P.card = k}).filter (fun P ↦ Disjoint S P.1)
  simp only [Matrix.trace, Matrix.diag_apply, twistedRdm_diag_apply]
  have hswap :
      (∑ P : {P : Finset (Fin l) // P.card = k},
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin l))).filter (Disjoint · P.1),
          (Complex.normSq (v S) : ℂ)) =
      ∑ S : Finset (Fin l), ∑ _P ∈ disjP S, (Complex.normSq (v S) : ℂ) := by
    simp_rw [disjP, Finset.sum_filter]
    exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : (disjP S).card = ((Sᶜ).powersetCard k).card :=
    Finset.card_bij (fun P _ ↦ P.1)
      (fun P hP ↦ Finset.mem_powersetCard.mpr
        ⟨Finset.subset_compl_iff_disjoint_left.mpr (Finset.mem_filter.mp hP).2, P.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      fun R hR ↦
        ⟨⟨R, (Finset.mem_powersetCard.mp hR).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.subset_compl_iff_disjoint_left.mp (Finset.mem_powersetCard.mp hR).1⟩,
          rfl⟩
  rw [hcard, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin]

private lemma sum_inj_fockInner_eq {l k : ℕ} (v : FockSpace l)
    (M : (Fin k → Fin l) → FockSpace l →ₗ[ℂ] FockSpace l)
    (tgt : Finset (Fin l) → Finset (Fin l))
    (hM : ∀ f S, M f v S = if ∀ a : Fin k, f a ∈ tgt S then v S else 0) :
    (∑ f ∈ (Finset.univ : Finset (Fin k → Fin l)).filter Function.Injective,
      fockInner v (M f v)) =
      ∑ S : Finset (Fin l), ((tgt S).card.descFactorial k : ℂ) * (Complex.normSq (v S) : ℂ) := by
  have hinner : ∀ f : Fin k → Fin l,
      fockInner v (M f v) =
        ∑ S : Finset (Fin l),
          if ∀ a : Fin k, f a ∈ tgt S then (Complex.normSq (v S) : ℂ) else 0 := fun f ↦ by
    rw [fockInner_def]; refine Finset.sum_congr rfl fun S _ ↦ ?_; rw [hM]
    by_cases h : ∀ a : Fin k, f a ∈ tgt S <;> [simp [h, mul_comm, Complex.mul_conj]; simp [h]]
  simp_rw [hinner]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul,
    card_inj_into_finset]

/-- Ordered-tuple number-operator expansion of $k!\,\mathrm{Tr}[\rho_k]$:
$k!\,\mathrm{Tr}[\rho_k] = \sum_{i_1 \neq \dots \neq i_k}
\bra{v} n_{i_1} \cdots n_{i_k} \ket{v}$. -/
theorem factorial_mul_trace_rdm_eq_sum_modeNumberProd {l : ℕ} (k : ℕ) (v : FockSpace l) :
    (k.factorial : ℂ) * (rdm k v).trace =
      ∑ f ∈ (Finset.univ : Finset (Fin k → Fin l)).filter Function.Injective,
        fockInner v (modeNumberProd f v) := by
  rw [trace_rdm_eq_sum_choose, Finset.mul_sum,
    sum_inj_fockInner_eq v modeNumberProd id (fun f S ↦ modeNumberProd_apply f v S)]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [id_eq, ← mul_assoc]; congr 1
  exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose S.card k).symm

/-- Ordered-tuple hole-operator expansion of $k!\,\mathrm{Tr}[\tilde{\rho}_k]$:
$$k!\,\mathrm{Tr}[\tilde{\rho}_k] =
  \sum_{i_1 \neq \dots \neq i_k} \bra{v} (1 - n_{i_1}) \cdots (1 - n_{i_k}) \ket{v}.$$ -/
theorem factorial_mul_trace_twistedRdm_eq_sum_modeHoleProd {l : ℕ} (k : ℕ) (v : FockSpace l) :
    (k.factorial : ℂ) * (twistedRdm k v).trace =
      ∑ f ∈ (Finset.univ : Finset (Fin k → Fin l)).filter Function.Injective,
        fockInner v (modeHoleProd f v) := by
  rw [trace_twistedRdm_eq_sum_choose, Finset.mul_sum,
    sum_inj_fockInner_eq v modeHoleProd compl fun f S ↦ by
      rw [modeHoleProd_apply]; exact ite_congr (by simp) (fun _ ↦ rfl) (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.card_compl, Fintype.card_fin, ← mul_assoc]; congr 1
  exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (l - S.card) k).symm

/-- Exact trace of the $k$-RDM on any $n$-particle state:
$\mathrm{Tr}[\rho_k(\ket{v})] = \binom{n}{k} \|v\|^2$. -/
theorem trace_rdm {l k n : ℕ} {v : FockSpace l} (hv : IsNParticleState n v) :
    (rdm k v).trace = (n.choose k : ℂ) * (fockNormSq v : ℂ) := by
  have hv' := (isNParticleState_iff n v).mp hv
  rw [trace_rdm_eq_sum_choose, fockNormSq_def, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hS : v S = 0 <;> [simp [hS]; rw [hv' S hS]]

/-- Exact trace of the twisted $k$-RDM on any $n$-particle state:
$\mathrm{Tr}[\tilde{\rho}_k(\ket{v})] = \binom{l - n}{k} \|v\|^2$. -/
theorem trace_twistedRdm {l k n : ℕ} {v : FockSpace l} (hv : IsNParticleState n v) :
    (twistedRdm k v).trace = ((l - n).choose k : ℂ) * (fockNormSq v : ℂ) := by
  have hv' := (isNParticleState_iff n v).mp hv
  rw [trace_twistedRdm_eq_sum_choose, fockNormSq_def, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hS : v S = 0 <;> [simp [hS]; rw [hv' S hS]]

/-- Closed-form ordered-tuple expectation value
$\sum_{i_1 \neq \dots \neq i_k} \bra{v} n_{i_1} \cdots n_{i_k} \ket{v} =
\frac{n!}{(n - k)!} \|v\|^2$ on an $n$-particle state. -/
theorem sum_modeNumberProd_eq_descFactorial {l k n : ℕ} {v : FockSpace l}
    (hv : IsNParticleState n v) :
    (∑ f ∈ (Finset.univ : Finset (Fin k → Fin l)).filter Function.Injective,
        fockInner v (modeNumberProd f v)) =
      (n.descFactorial k : ℂ) * (fockNormSq v : ℂ) := by
  rw [← factorial_mul_trace_rdm_eq_sum_modeNumberProd, trace_rdm hv, ← mul_assoc]
  congr 1
  exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n k).symm

/-- Recursive formula for distinct-index occupation expectations on an $n$-particle state:
$$\sum_{i_1 \neq \dots \neq i_{k+1}} \bra{v} n_{i_1} \cdots n_{i_{k+1}} \ket{v} =
  (n - k) \sum_{i_1 \neq \dots \neq i_k} \bra{v} n_{i_1} \cdots n_{i_k} \ket{v}.$$ -/
theorem sum_modeNumberProd_succ {l k n : ℕ} {v : FockSpace l} (hv : IsNParticleState n v) :
    (∑ f ∈ (Finset.univ : Finset (Fin (k + 1) → Fin l)).filter Function.Injective,
        fockInner v (modeNumberProd f v)) =
      ((n - k : ℕ) : ℂ) *
        ∑ g ∈ (Finset.univ : Finset (Fin k → Fin l)).filter Function.Injective,
          fockInner v (modeNumberProd g v) := by
  rw [sum_modeNumberProd_eq_descFactorial hv, sum_modeNumberProd_eq_descFactorial hv,
    Nat.descFactorial_succ, Nat.cast_mul, mul_assoc]

/-- Closed-form ordered-tuple hole-operator expectation value
$\sum_{i_1 \neq \dots \neq i_k} \bra{v} (1 - n_{i_1}) \cdots (1 - n_{i_k}) \ket{v} =
\frac{(l - n)!}{(l - n - k)!} \|v\|^2$ on an $n$-particle state. -/
theorem sum_modeHoleProd_eq_descFactorial {l k n : ℕ} {v : FockSpace l}
    (hv : IsNParticleState n v) :
    (∑ f ∈ (Finset.univ : Finset (Fin k → Fin l)).filter Function.Injective,
        fockInner v (modeHoleProd f v)) =
      ((l - n).descFactorial k : ℂ) * (fockNormSq v : ℂ) := by
  rw [← factorial_mul_trace_twistedRdm_eq_sum_modeHoleProd, trace_twistedRdm hv, ← mul_assoc]
  congr 1
  exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (l - n) k).symm

/-- Homogeneous upper bound on the order-$k$ twisted purity for any $n$-particle state:
$$\omega_k(\ket{v}) \le \binom{n}{k} \binom{l - n}{k} \|v\|^4.$$ -/
theorem twistedPurity_le_choose_mul_choose_mul_normSq {l k n : ℕ} {v : FockSpace l}
    (hv : IsNParticleState n v) :
    twistedPurity k v ≤ (n.choose k : ℝ) * ((l - n).choose k : ℝ) * fockNormSq v ^ 2 := by
  have htr_rdm : (rdm k v).trace.re = (n.choose k : ℝ) * fockNormSq v := by
    simpa using congrArg Complex.re (trace_rdm (k := k) hv)
  have htr_trdm : (twistedRdm k v).trace.re = ((l - n).choose k : ℝ) * fockNormSq v := by
    simpa using congrArg Complex.re (trace_twistedRdm (k := k) hv)
  have hb₁ : ((twistedRdm k v)ᴴ * twistedRdm k v).trace.re ≤
      (((l - n).choose k : ℝ) * fockNormSq v) ^ 2 := by
    rw [← htr_trdm]
    exact trace_conjTranspose_mul_self_re_le_sq_trace_re (posSemidef_twistedRdm k v)
  have hb₂ : ((rdm k v)ᴴ * rdm k v).trace.re ≤ ((n.choose k : ℝ) * fockNormSq v) ^ 2 := by
    rw [← htr_rdm]
    exact trace_conjTranspose_mul_self_re_le_sq_trace_re (posSemidef_rdm k v)
  have hmul :
      ((twistedRdm k v)ᴴ * twistedRdm k v).trace.re * ((rdm k v)ᴴ * rdm k v).trace.re ≤
        ((n.choose k : ℝ) * ((l - n).choose k : ℝ) * fockNormSq v ^ 2) ^ 2 := by
    calc ((twistedRdm k v)ᴴ * twistedRdm k v).trace.re * ((rdm k v)ᴴ * rdm k v).trace.re
        ≤ (((l - n).choose k : ℝ) * fockNormSq v) ^ 2 *
            ((n.choose k : ℝ) * fockNormSq v) ^ 2 :=
          mul_le_mul hb₁ hb₂ (trace_conjTranspose_mul_self_re_nonneg (rdm k v)) (sq_nonneg _)
      _ = ((n.choose k : ℝ) * ((l - n).choose k : ℝ) * fockNormSq v ^ 2) ^ 2 := by ring
  have hrhs_nonneg : 0 ≤ (n.choose k : ℝ) * ((l - n).choose k : ℝ) * fockNormSq v ^ 2 := by
    positivity
  calc twistedPurity k v
      ≤ Real.sqrt (((twistedRdm k v)ᴴ * twistedRdm k v).trace.re *
          ((rdm k v)ᴴ * rdm k v).trace.re) := twistedPurity_le_sqrt_trace_conjTranspose_mul k v
    _ ≤ Real.sqrt (((n.choose k : ℝ) * ((l - n).choose k : ℝ) * fockNormSq v ^ 2) ^ 2) :=
        Real.sqrt_le_sqrt hmul
    _ = (n.choose k : ℝ) * ((l - n).choose k : ℝ) * fockNormSq v ^ 2 :=
        Real.sqrt_sq hrhs_nonneg

/-- Universal upper bound on the order-$k$ twisted purity for any normalized $n$-particle state:
$$\omega_k(\ket{v}) \le \binom{n}{k} \binom{l - n}{k}.$$ -/
theorem twistedPurity_le_choose_mul_choose {l k n : ℕ} {v : FockSpace l}
    (hv : IsNParticleState n v) (hnorm : fockNormSq v = 1) :
    twistedPurity k v ≤ (n.choose k : ℝ) * ((l - n).choose k : ℝ) := by
  simpa [hnorm] using twistedPurity_le_choose_mul_choose_mul_normSq (k := k) hv

end TwistedPurityUpperBound

/-! ### 4. $(l, n) = (8, 4)$ Bell-like vs GHZ-like correlated states -/

section EightFourExamples

/-- Normalized $(8, 4)$ Bell-like two-determinant state
$\ket{v_1} = \frac{1}{\sqrt{2}}(\ket{\{0, 1, 2, 3\}} + \ket{\{0, 1, 4, 5\}})$. -/
noncomputable def eightFourBell : FockSpace 8 :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (fockBasis {0, 1, 2, 3} + fockBasis {0, 1, 4, 5})

/-- Definitional formula for `eightFourBell`. -/
theorem eightFourBell_def :
    eightFourBell =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • (fockBasis {0, 1, 2, 3} + fockBasis {0, 1, 4, 5}) := by
  rfl

/-- Coordinate evaluation of `eightFourBell`. -/
@[simp] theorem eightFourBell_apply (S : Finset (Fin 8)) :
    eightFourBell S =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        ((if S = {0, 1, 2, 3} then 1 else 0) + (if S = {0, 1, 4, 5} then 1 else 0)) := by
  rw [eightFourBell_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul, fockBasis_apply,
    fockBasis_apply]

/-- Normalized $(8, 4)$ GHZ-like two-determinant state
$\ket{v_2} = \frac{1}{\sqrt{2}}(\ket{\{0, 1, 2, 3\}} + \ket{\{4, 5, 6, 7\}})$. -/
noncomputable def eightFourGHZ : FockSpace 8 :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (fockBasis {0, 1, 2, 3} + fockBasis {4, 5, 6, 7})

/-- Definitional formula for `eightFourGHZ`. -/
theorem eightFourGHZ_def :
    eightFourGHZ =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • (fockBasis {0, 1, 2, 3} + fockBasis {4, 5, 6, 7}) := by
  rfl

/-- Coordinate evaluation of `eightFourGHZ`. -/
@[simp] theorem eightFourGHZ_apply (S : Finset (Fin 8)) :
    eightFourGHZ S =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        ((if S = {0, 1, 2, 3} then 1 else 0) + (if S = {4, 5, 6, 7} then 1 else 0)) := by
  rw [eightFourGHZ_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul, fockBasis_apply,
    fockBasis_apply]

private lemma inv_sqrt_two_mul_self :
    (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hne2]; linarith

private lemma normSq_inv_sqrt_two_cast :
    (Complex.normSq ((1 / Real.sqrt 2 : ℝ) : ℂ) : ℂ) = 1 / 2 := by
  rw [Complex.normSq_ofReal, inv_sqrt_two_mul_self]; push_cast; ring

private lemma support_two_fockBasis {l : ℕ} {S₁ S₂ S : Finset (Fin l)}
    (hS : (((1 / Real.sqrt 2 : ℝ) : ℂ) • (fockBasis S₁ + fockBasis S₂)) S ≠ 0) :
    S = S₁ ∨ S = S₂ := by
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, fockBasis_apply] at hS
  by_contra hnot; push Not at hnot; rcases hnot with ⟨h₁, h₂⟩; simp [h₁, h₂] at hS

private lemma isNParticleState_two_fockBasis {l n : ℕ} {S₁ S₂ : Finset (Fin l)}
    (h₁ : S₁.card = n) (h₂ : S₂.card = n) :
    IsNParticleState n (((1 / Real.sqrt 2 : ℝ) : ℂ) • (fockBasis S₁ + fockBasis S₂)) :=
  (isNParticleState_iff n _).mpr fun S hS ↦ by
    rcases support_two_fockBasis hS with rfl | rfl <;> assumption

private lemma sum_filter_ite_eq {α : Type*} [Fintype α] [DecidableEq α] (P : α → Prop)
    [DecidablePred P] (a : α) (c : ℂ) :
    (∑ x ∈ (Finset.univ : Finset α).filter P, if x = a then c else 0) =
      if P a then c else 0 := by
  by_cases hPa : P a
  · rw [Finset.sum_eq_single a]
    · simp [hPa]
    · intro x _ hxa; simp [hxa]
    · intro hm; exact False.elim (hm (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hPa⟩))
  · simp only [hPa, ↓reduceIte]
    exact Finset.sum_eq_zero fun x hx ↦
      ite_eq_right_iff.mpr fun hxa ↦ False.elim (hPa (hxa ▸ (Finset.mem_filter.mp hx).2))

private lemma sum_filter_normSq_two_fockBasis {l : ℕ} {S₁ S₂ : Finset (Fin l)} (hne : S₁ ≠ S₂)
    (P : Finset (Fin l) → Prop) [DecidablePred P] :
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin l))).filter P,
        (Complex.normSq
          ((((1 / Real.sqrt 2 : ℝ) : ℂ) • (fockBasis S₁ + fockBasis S₂)) S) : ℂ) =
      (if P S₁ then (1 / 2 : ℂ) else 0) + (if P S₂ then (1 / 2 : ℂ) else 0) := by
  have hval : ∀ S : Finset (Fin l),
      (Complex.normSq
        ((((1 / Real.sqrt 2 : ℝ) : ℂ) • (fockBasis S₁ + fockBasis S₂)) S) : ℂ) =
        (if S = S₁ then (1 / 2 : ℂ) else 0) + (if S = S₂ then (1 / 2 : ℂ) else 0) := fun S ↦ by
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, map_mul, Complex.ofReal_mul,
      normSq_inv_sqrt_two_cast, fockBasis_apply]
    by_cases h₁ : S = S₁
    · subst h₁; simp [hne]
    · by_cases h₂ : S = S₂
      · subst h₂; simp [hne.symm]
      · simp [h₁, h₂]
  simp_rw [hval, Finset.sum_add_distrib, sum_filter_ite_eq]

private lemma fockNormSq_two_fockBasis {l : ℕ} {S₁ S₂ : Finset (Fin l)} (hne : S₁ ≠ S₂) :
    fockNormSq (((1 / Real.sqrt 2 : ℝ) : ℂ) • (fockBasis S₁ + fockBasis S₂)) = 1 := by
  apply Complex.ofReal_injective
  rw [fockNormSq_def, Complex.ofReal_sum]
  have huniv : (Finset.univ : Finset (Finset (Fin l))) =
      (Finset.univ : Finset (Finset (Fin l))).filter (fun _ ↦ True) := by simp
  rw [huniv, sum_filter_normSq_two_fockBasis hne]; norm_num

private lemma hasBoundedHammingDiameter_two_fockBasis {l k : ℕ} {S₁ S₂ : Finset (Fin l)}
    (hk : 0 < k) (hd : (symmDiff S₁ S₂).card < 2 * k) :
    HasBoundedHammingDiameter k
      (((1 / Real.sqrt 2 : ℝ) : ℂ) • (fockBasis S₁ + fockBasis S₂)) :=
  fun A B hA hB ↦ by
    rcases support_two_fockBasis hA with rfl | rfl <;>
      rcases support_two_fockBasis hB with rfl | rfl
    · simp; omega
    · exact hd
    · rwa [symmDiff_comm]
    · simp; omega

/-- `eightFourBell` is a 4-particle state. -/
theorem isNParticleState_eightFourBell : IsNParticleState 4 eightFourBell :=
  isNParticleState_two_fockBasis (by decide) (by decide)

/-- `eightFourBell` is normalized (`fockNormSq eightFourBell = 1`). -/
@[simp] theorem fockNormSq_eightFourBell : fockNormSq eightFourBell = 1 :=
  fockNormSq_two_fockBasis (by decide)

/-- `eightFourBell` obeys the bounded Hamming-diameter condition for `k = 3`. -/
theorem hasBoundedHammingDiameter_three_eightFourBell :
    HasBoundedHammingDiameter 3 eightFourBell :=
  hasBoundedHammingDiameter_two_fockBasis (by decide) (by decide)

/-- `eightFourBell` belongs to the correlated class $\mathcal{G}_3$. -/
theorem inCorrelatedClass_three_eightFourBell : InCorrelatedClass 3 4 eightFourBell :=
  inCorrelatedClass_of_hasBoundedHammingDiameter
    isNParticleState_eightFourBell hasBoundedHammingDiameter_three_eightFourBell

private lemma oneRdm_two_fockBasis_offDiag {l : ℕ} {S₁ S₂ : Finset (Fin l)}
    (hd : 2 < (symmDiff S₁ S₂).card) {p q : Fin l} (hpq : p ≠ q) :
    oneRdm (((1 / Real.sqrt 2 : ℝ) : ℂ) • (fockBasis S₁ + fockBasis S₂)) p q = 0 := by
  rw [oneRdm_eq_fockInner_annih, map_smul, map_smul, fockInner_smul_left, fockInner_smul_right,
    map_add, map_add, fockInner_add_left, fockInner_add_right, fockInner_add_right]
  have hterm : ∀ A B : Finset (Fin l), A = S₁ ∨ A = S₂ → B = S₁ ∨ B = S₂ →
      fockInner (annih q (fockBasis A)) (annih p (fockBasis B)) = 0 := by
    intro A B hA hB
    rw [annih_fockBasis, annih_fockBasis]
    by_cases hqA : q ∈ A <;> by_cases hpB : p ∈ B
    · simp only [hqA, hpB, ↓reduceIte, fockInner_smul_left, fockInner_smul_right,
        fockInner_fockBasis]
      have hne : A \ {q} ≠ B \ {p} := by
        intro heq
        have hAB_eq : B = insert p (A \ {q}) := by
          rw [heq, Finset.sdiff_singleton_eq_erase, Finset.insert_erase hpB]
        have hA_eq : A = insert q (A \ {q}) := by
          rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase hqA]
        by_cases hsame : A = B
        · subst hsame
          have hpA : p ∈ A := by rw [hAB_eq]; exact Finset.mem_insert_self p _
          have hpnot : p ∉ A \ {q} := fun hm ↦
            (Finset.mem_sdiff.mp (heq ▸ hm)).2 (Finset.mem_singleton_self p)
          exact hpnot (Finset.mem_sdiff.mpr ⟨hpA, Finset.notMem_singleton.mpr hpq⟩)
        · have hbound : (symmDiff A B).card ≤ 2 := by
            have hsub : symmDiff A B ⊆ {p, q} := by
              intro x hx; rw [hA_eq, hAB_eq] at hx
              simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
              rcases hx with (⟨rfl | hx', hnot⟩ | ⟨rfl | hx', hnot⟩)
              · exact Or.inr rfl
              · exact False.elim (hnot (Or.inr hx'))
              · exact Or.inl rfl
              · exact False.elim (hnot (Or.inr hx'))
            exact (Finset.card_le_card hsub).trans (Finset.card_insert_le p {q})
          rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
          · exact hsame rfl
          · omega
          · rw [symmDiff_comm] at hbound; omega
          · exact hsame rfl
      simp [hne]
    · simp [hqA, hpB]
    · simp [hqA, hpB]
    · simp [hqA, hpB]
  rw [hterm S₁ S₁ (Or.inl rfl) (Or.inl rfl), hterm S₁ S₂ (Or.inl rfl) (Or.inr rfl),
    hterm S₂ S₁ (Or.inr rfl) (Or.inl rfl), hterm S₂ S₂ (Or.inr rfl) (Or.inr rfl)]
  simp

private lemma oneRdm_two_fockBasis_diag {l : ℕ} {S₁ S₂ : Finset (Fin l)} (hne : S₁ ≠ S₂)
    (p : Fin l) :
    oneRdm (((1 / Real.sqrt 2 : ℝ) : ℂ) • (fockBasis S₁ + fockBasis S₂)) p p =
      (if p ∈ S₁ then (1 / 2 : ℂ) else 0) + (if p ∈ S₂ then (1 / 2 : ℂ) else 0) := by
  have heq : oneRdm (((1 / Real.sqrt 2 : ℝ) : ℂ) • (fockBasis S₁ + fockBasis S₂)) p p =
      rdm 1 (((1 / Real.sqrt 2 : ℝ) : ℂ) • (fockBasis S₁ + fockBasis S₂))
        ⟨{p}, Finset.card_singleton p⟩ ⟨{p}, Finset.card_singleton p⟩ := by
    simp [oneRdm_apply, rdm_apply]
  rw [heq, rdm_diag_apply, sum_filter_normSq_two_fockBasis hne]; simp

/-- Exact single-body twisted purity $\omega_1(\ket{v_1}) = 1$ of `eightFourBell`. -/
@[simp] theorem twistedPurity_one_eightFourBell : twistedPurity 1 eightFourBell = 1 := by
  let S₁ : Finset (Fin 8) := {0, 1, 2, 3}
  let S₂ : Finset (Fin 8) := {0, 1, 4, 5}
  have hd_card : (symmDiff S₁ S₂).card = 4 := by decide
  have hne : S₁ ≠ S₂ := by decide
  apply Complex.ofReal_injective
  rw [twistedPurity_one_eq_trace_sub_sq fockNormSq_eightFourBell]
  have hdiag : ∀ p : Fin 8,
      (oneRdm eightFourBell * oneRdm eightFourBell) p p =
        oneRdm eightFourBell p p * oneRdm eightFourBell p p := fun p ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single p]
    · intro q _ hqp
      rw [eightFourBell_def, oneRdm_two_fockBasis_offDiag (by decide) hqp.symm, zero_mul]
    · intro hp; exact False.elim (hp (Finset.mem_univ p))
  have hterm : ∀ p : Fin 8,
      oneRdm eightFourBell p p - oneRdm eightFourBell p p * oneRdm eightFourBell p p =
        if p ∈ symmDiff S₁ S₂ then (1 / 4 : ℂ) else 0 := fun p ↦ by
    have hp : oneRdm eightFourBell p p =
        (if p ∈ S₁ then (1 / 2 : ℂ) else 0) + (if p ∈ S₂ then (1 / 2 : ℂ) else 0) := by
      rw [eightFourBell_def]; exact oneRdm_two_fockBasis_diag hne p
    rw [hp]
    by_cases h₁ : p ∈ S₁ <;> by_cases h₂ : p ∈ S₂ <;>
      simp [Finset.mem_symmDiff, h₁, h₂] <;> norm_num
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.sub_apply, hdiag, hterm]
  rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul, hd_card]
  norm_num

/-- Non-vanishing of $\omega_1(\ket{v_1})$. -/
theorem twistedPurity_one_eightFourBell_ne_zero : twistedPurity 1 eightFourBell ≠ 0 := by
  rw [twistedPurity_one_eightFourBell]; norm_num

/-- `eightFourBell` is not a Slater determinant state ($\ket{v_1} \notin \mathcal{G}_1$). -/
theorem not_inCorrelatedClass_one_eightFourBell : ¬ InCorrelatedClass 1 4 eightFourBell := by
  rw [← twistedPurity_eq_zero_iff isNParticleState_eightFourBell]
  exact twistedPurity_one_eightFourBell_ne_zero

/-- `eightFourGHZ` is a 4-particle state. -/
theorem isNParticleState_eightFourGHZ : IsNParticleState 4 eightFourGHZ :=
  isNParticleState_two_fockBasis (by decide) (by decide)

/-- `eightFourGHZ` is normalized (`fockNormSq eightFourGHZ = 1`). -/
@[simp] theorem fockNormSq_eightFourGHZ : fockNormSq eightFourGHZ = 1 :=
  fockNormSq_two_fockBasis (by decide)

/-- `eightFourGHZ` obeys the bounded Hamming-diameter condition for `k = 5`. -/
theorem hasBoundedHammingDiameter_five_eightFourGHZ :
    HasBoundedHammingDiameter 5 eightFourGHZ :=
  hasBoundedHammingDiameter_two_fockBasis (by decide) (by decide)

/-- `eightFourGHZ` belongs to the correlated class $\mathcal{G}_5$. -/
theorem inCorrelatedClass_five_eightFourGHZ : InCorrelatedClass 5 4 eightFourGHZ :=
  inCorrelatedClass_of_hasBoundedHammingDiameter
    isNParticleState_eightFourGHZ hasBoundedHammingDiameter_five_eightFourGHZ

private lemma rdm_three_eightFourGHZ_offDiag
    {Q P : {P : Finset (Fin 8) // P.card = 3}} (hQP : Q ≠ P) :
    rdm 3 eightFourGHZ Q P = 0 := by
  let S₁ : Finset (Fin 8) := {0, 1, 2, 3}
  let S₂ : Finset (Fin 8) := {4, 5, 6, 7}
  have hdisj : Disjoint S₁ S₂ := by decide
  have hc₁ : S₁.card = 4 := by decide
  have hc₂ : S₂.card = 4 := by decide
  rw [eightFourGHZ_def, rdm_eq_fockInner_annihMonomial, map_smul, map_smul, fockInner_smul_left,
    fockInner_smul_right, map_add, map_add, fockInner_add_left, fockInner_add_right,
    fockInner_add_right]
  have hterm : ∀ A B : Finset (Fin 8), (A = S₁ ∨ A = S₂) → (B = S₁ ∨ B = S₂) →
      fockInner (annihMonomial P.1 (fockBasis A)) (annihMonomial Q.1 (fockBasis B)) = 0 := by
    intro A B hA hB
    rw [annihMonomial_fockBasis, annihMonomial_fockBasis]
    by_cases hPA : P.1 ⊆ A <;> by_cases hQB : Q.1 ⊆ B
    · simp only [hPA, hQB, ↓reduceIte, fockInner_smul_left, fockInner_smul_right,
        fockInner_fockBasis]
      have hne : A \ P.1 ≠ B \ Q.1 := by
        intro heq
        have hcA : A.card = 4 := by rcases hA with rfl | rfl <;> assumption
        have hpos : 0 < (A \ P.1).card := by
          rw [Finset.card_sdiff_of_subset hPA, hcA, P.2]; omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        have hxA : x ∈ A := (Finset.mem_sdiff.mp hx).1
        have hxB : x ∈ B := (Finset.mem_sdiff.mp (heq ▸ hx)).1
        have hAB : A = B := by
          rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
          · rfl
          · exact False.elim (Finset.disjoint_left.mp hdisj hxA hxB)
          · exact False.elim (Finset.disjoint_left.mp hdisj hxB hxA)
          · rfl
        subst hAB
        have hPQ : P.1 = Q.1 := by
          rw [← Finset.sdiff_sdiff_eq_self hPA, heq, Finset.sdiff_sdiff_eq_self hQB]
        exact hQP (Subtype.ext hPQ.symm)
      simp [hne]
    · simp [hPA, hQB]
    · simp [hPA, hQB]
    · simp [hPA, hQB]
  rw [hterm S₁ S₁ (Or.inl rfl) (Or.inl rfl), hterm S₁ S₂ (Or.inl rfl) (Or.inr rfl),
    hterm S₂ S₁ (Or.inr rfl) (Or.inl rfl), hterm S₂ S₂ (Or.inr rfl) (Or.inr rfl)]
  simp

/-- Exact order-3 twisted purity $\omega_3(\ket{v_2}) = 2$ of `eightFourGHZ`. -/
@[simp] theorem twistedPurity_three_eightFourGHZ : twistedPurity 3 eightFourGHZ = 2 := by
  let S₁ : Finset (Fin 8) := {0, 1, 2, 3}
  let S₂ : Finset (Fin 8) := {4, 5, 6, 7}
  have hdisj : Disjoint S₁ S₂ := by decide
  have hne : S₁ ≠ S₂ := by decide
  apply Complex.ofReal_injective
  rw [twistedPurity_eq_trace_rdm_mul_twistedRdm]
  have htr : ((rdm 3 eightFourGHZ) * (twistedRdm 3 eightFourGHZ)).trace =
      ∑ P : {P : Finset (Fin 8) // P.card = 3},
        rdm 3 eightFourGHZ P P * twistedRdm 3 eightFourGHZ P P := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    rw [Finset.sum_eq_single Q]
    · intro P _ hPQ; rw [rdm_three_eightFourGHZ_offDiag hPQ.symm, zero_mul]
    · intro hQ; exact False.elim (hQ (Finset.mem_univ Q))
  rw [htr]
  have hterm : ∀ P : {P : Finset (Fin 8) // P.card = 3},
      rdm 3 eightFourGHZ P P * twistedRdm 3 eightFourGHZ P P =
        (if P.1 ⊆ S₁ then (1 / 4 : ℂ) else 0) + (if P.1 ⊆ S₂ then (1 / 4 : ℂ) else 0) := by
    intro P
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by rw [P.2]; decide)
    rw [rdm_diag_apply, twistedRdm_diag_apply, eightFourGHZ_def,
      sum_filter_normSq_two_fockBasis hne, sum_filter_normSq_two_fockBasis hne]
    by_cases h₁ : P.1 ⊆ S₁
    · have h₂ : ¬(P.1 ⊆ S₂) := fun h ↦ Finset.disjoint_left.mp hdisj (h₁ hx₀) (h hx₀)
      have hd₁ : ¬ Disjoint S₁ P.1 := fun hd ↦ Finset.disjoint_left.mp hd (h₁ hx₀) hx₀
      have hd₂ : Disjoint S₂ P.1 := Disjoint.mono_right h₁ hdisj.symm
      simp only [h₁, h₂, hd₁, hd₂, ↓reduceIte]; norm_num
    · by_cases h₂ : P.1 ⊆ S₂
      · have hd₁ : Disjoint S₁ P.1 := Disjoint.mono_right h₂ hdisj
        have hd₂ : ¬ Disjoint S₂ P.1 := fun hd ↦ Finset.disjoint_left.mp hd (h₂ hx₀) hx₀
        simp only [h₁, h₂, hd₁, hd₂, ↓reduceIte]; norm_num
      · simp only [h₁, h₂, ↓reduceIte, add_zero, zero_mul]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hcount : ∀ S : Finset (Fin 8),
      (∑ P : {P : Finset (Fin 8) // P.card = 3}, if P.1 ⊆ S then (1 / 4 : ℂ) else 0) =
        (1 / 4 : ℂ) * ((S.powersetCard 3).card : ℂ) := fun S ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    exact Finset.card_bij (fun P _ ↦ P.1)
      (fun P hP ↦ Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hP).2, P.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      fun R hR ↦
        ⟨⟨R, (Finset.mem_powersetCard.mp hR).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_powersetCard.mp hR).1⟩, rfl⟩
  rw [hcount S₁, hcount S₂, Finset.card_powersetCard, Finset.card_powersetCard]
  have hc₁ : S₁.card = 4 := by decide
  have hc₂ : S₂.card = 4 := by decide
  rw [hc₁, hc₂]; norm_num

/-- Non-vanishing of $\omega_3(\ket{v_2})$. -/
theorem twistedPurity_three_eightFourGHZ_ne_zero : twistedPurity 3 eightFourGHZ ≠ 0 := by
  rw [twistedPurity_three_eightFourGHZ]; norm_num

/-- `eightFourGHZ` does not belong to $\mathcal{G}_3$. -/
theorem not_inCorrelatedClass_three_eightFourGHZ : ¬ InCorrelatedClass 3 4 eightFourGHZ := by
  rw [← twistedPurity_eq_zero_iff isNParticleState_eightFourGHZ]
  exact twistedPurity_three_eightFourGHZ_ne_zero

/-- `eightFourGHZ` fails the bounded Hamming-diameter condition for `k = 3` in every
single-particle mode basis `U ∈ U(8)`. -/
theorem not_hasBoundedHammingDiameter_three_singleParticleLift_eightFourGHZ
    (U : Matrix.unitaryGroup (Fin 8) ℂ) :
    ¬ HasBoundedHammingDiameter 3 (singleParticleLift U.1 eightFourGHZ) := by
  intro hd
  exact not_inCorrelatedClass_three_eightFourGHZ
    (inCorrelatedClass_of_exists_unitary_hasBoundedHammingDiameter
      isNParticleState_eightFourGHZ ⟨U, hd⟩)

end EightFourExamples

end Papers.arxiv_2309_07956
