module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. M. Rahmatullaev, M. A. Rasulova, J. N
   Asqarov, "Ground states and Gibbs measures of Ising model with competing interactions and an
   external field on a Cayley tree", arXiv:2303.03045 (v1), https://arxiv.org/abs/2303.03045v1,
   DOI: https://doi.org/10.1007/s10955-023-03129-z. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Papers.arxiv_2303_03045.GroundStates

/-!
# Peierls Condition, Spectral Gap, and Conditional Hamiltonians

Formalization of Section 4 (Definitions 6–7, Eq. (17), and Theorem 6) together with the
conditional Hamiltonian and boundary decompositions from Section 5 (Eq. (18)) of Rahmatullaev,
Rasulova, and Asqarov (`arXiv:2303.03045v1`).

## Main declarations

* `Papers.arxiv_2303_03045.IsImproperBall`, `Papers.arxiv_2303_03045.improperBalls`,
  `Papers.arxiv_2303_03045.configBoundaryVertices`,
  `Papers.arxiv_2303_03045.improperBalls_finite`.
* `Papers.arxiv_2303_03045.PeierlsCondition`, `Papers.arxiv_2303_03045.peierlsParamSet`,
  `Papers.arxiv_2303_03045.peierlsParamSet_eq_interior_union`,
  `Papers.arxiv_2303_03045.energyLevelFinset`, `Papers.arxiv_2303_03045.peierlsGap`,
  `Papers.arxiv_2303_03045.peierlsGap_pos`,
  `Papers.arxiv_2303_03045.peierlsGap_le_constFieldBallEnergy_sub`,
  `Papers.arxiv_2303_03045.theorem6_peierls_condition_general`,
  `Papers.arxiv_2303_03045.theorem6_peierls_condition`,
  `Papers.arxiv_2303_03045.exists_peierlsCondition_intended_domain_witness`.
* `Papers.arxiv_2303_03045.ballDomainCenters`, `Papers.arxiv_2303_03045.ballDomain`,
  `Papers.arxiv_2303_03045.condHam`,
  `Papers.arxiv_2303_03045.condHam_eq_sum_ballDomainCenters`,
  `Papers.arxiv_2303_03045.extendPlusConfig`, `Papers.arxiv_2303_03045.plusBallConfig`,
  `Papers.arxiv_2303_03045.boundaryPlusBalls`, `Papers.arxiv_2303_03045.boundaryMinusBalls`.

## Source correspondence

Corresponds to Section 4 and the initial setup of Section 5 of `arXiv:2303.03045v1`:
* Definition 6 (improper unit balls and $\partial(\sigma)$): `IsImproperBall`, `improperBalls`,
  `configBoundaryVertices`.
* Definition 7 (Peierls condition): `PeierlsCondition`.
* Equation (17) and $\mathbf{P} = \mathrm{int}\,A_{+,0} \cup \mathrm{int}\,A_{-,0}$:
  `peierlsGap`, `peierlsParamSet`, `peierlsParamSet_eq_interior_union`.
* Theorem 6: `theorem6_peierls_condition_general` and `theorem6_peierls_condition`.
* Equation (18) and $\partial_i^\pm(\sigma_n)$: `ballDomain`, `condHam`, `extendPlusConfig`,
  `plusBallConfig`, `boundaryPlusBalls`, `boundaryMinusBalls`.

## Formalization Notes

None for these definitions and statements.
-/

@[expose] public section

namespace Papers.arxiv_2303_03045

open Filter Topology ProbabilityTheory

section PeierlsCondition

/-- **Definition 6** (`arXiv:2303.03045`, Sec. 4): a unit ball $b \in M$ is *improper* for
configuration $\sigma$ if $\sigma_b \ne \varphi_b$ for every ground state $\varphi \in GS(H)$. -/
def IsImproperBall (k : ℕ) (J₁ J₂ α : ℝ) (σ : CayleyGroup k → Bool)
    (b : unitBallSet k) : Prop :=
  ∀ φ : CayleyGroup k → Bool, IsGroundState k J₁ J₂ α φ → ∃ x ∈ b.1, σ x ≠ φ x

/-- Definitional unfolding of `IsImproperBall`. -/
theorem isImproperBall_def (k : ℕ) (J₁ J₂ α : ℝ) (σ : CayleyGroup k → Bool)
    (b : unitBallSet k) :
    IsImproperBall k J₁ J₂ α σ b =
      (∀ φ : CayleyGroup k → Bool, IsGroundState k J₁ J₂ α φ → ∃ x ∈ b.1, σ x ≠ φ x) := rfl

@[simp, grind =] theorem isImproperBall_iff {k : ℕ} {J₁ J₂ α : ℝ}
    {σ : CayleyGroup k → Bool} {b : unitBallSet k} :
    IsImproperBall k J₁ J₂ α σ b ↔
      ∀ φ : CayleyGroup k → Bool, IsGroundState k J₁ J₂ α φ → ∃ x ∈ b.1, σ x ≠ φ x := Iff.rfl

/-- Set of improper unit balls of $\sigma$, whose cardinality is $|\partial(\sigma)|$. -/
def improperBalls (k : ℕ) (J₁ J₂ α : ℝ) (σ : CayleyGroup k → Bool) : Set (unitBallSet k) :=
  {b : unitBallSet k | IsImproperBall k J₁ J₂ α σ b}

/-- Definitional unfolding of `improperBalls`. -/
theorem improperBalls_def (k : ℕ) (J₁ J₂ α : ℝ) (σ : CayleyGroup k → Bool) :
    improperBalls k J₁ J₂ α σ = {b : unitBallSet k | IsImproperBall k J₁ J₂ α σ b} := rfl

@[simp, grind =] theorem mem_improperBalls_iff {k : ℕ} {J₁ J₂ α : ℝ}
    {σ : CayleyGroup k → Bool} {b : unitBallSet k} :
    b ∈ improperBalls k J₁ J₂ α σ ↔ IsImproperBall k J₁ J₂ α σ b := Iff.rfl

/-- Vertex boundary $\partial(\sigma)$ as the union of all improper unit balls (Definition 6). -/
def configBoundaryVertices (k : ℕ) (J₁ J₂ α : ℝ) (σ : CayleyGroup k → Bool) :
    Set (CayleyGroup k) :=
  ⋃ b ∈ improperBalls k J₁ J₂ α σ, (b.1 : Set (CayleyGroup k))

/-- Definitional unfolding of `configBoundaryVertices`. -/
theorem configBoundaryVertices_def (k : ℕ) (J₁ J₂ α : ℝ) (σ : CayleyGroup k → Bool) :
    configBoundaryVertices k J₁ J₂ α σ =
      ⋃ b ∈ improperBalls k J₁ J₂ α σ, (b.1 : Set (CayleyGroup k)) := rfl

@[simp, grind =] theorem mem_configBoundaryVertices_iff {k : ℕ} {J₁ J₂ α : ℝ}
    {σ : CayleyGroup k → Bool} {x : CayleyGroup k} :
    x ∈ configBoundaryVertices k J₁ J₂ α σ ↔
      ∃ b ∈ improperBalls k J₁ J₂ α σ, x ∈ b.1 := by
  simp [configBoundaryVertices_def]

/-- If $\sigma$ agrees almost everywhere with some ground state $\varphi$, it has finitely many
improper unit balls. -/
theorem improperBalls_finite {k : ℕ} {J₁ J₂ α : ℝ} {σ φ : CayleyGroup k → Bool}
    (hgs : IsGroundState k J₁ J₂ α φ) (hfin : {x : CayleyGroup k | σ x ≠ φ x}.Finite) :
    (improperBalls k J₁ J₂ α σ).Finite := by
  classical
  let S : Finset (CayleyGroup k) := hfin.toFinset
  let U : Finset (unitBallSet k) :=
    (S ∪ S.biUnion (directNeighbors k)).image fun c ↦ (⟨unitBall k c, c, rfl⟩ : unitBallSet k)
  refine (U.finite_toSet).subset fun b hb ↦ ?_
  obtain ⟨x, hxb, hxne⟩ := (mem_improperBalls_iff.mp hb) φ hgs
  have hxS : x ∈ S := hfin.mem_toFinset.mpr hxne
  have hcb : (⟨unitBall k (unitBallCenter b), unitBallCenter b, rfl⟩ : unitBallSet k) = b :=
    Subtype.ext (unitBall_unitBallCenter b)
  rw [Finset.mem_coe, ← hcb]
  refine Finset.mem_image.mpr ⟨unitBallCenter b, ?_, rfl⟩
  rw [← unitBall_unitBallCenter b, mem_unitBall_iff] at hxb
  rcases Nat.lt_or_eq_of_le hxb with h0 | h1
  · have hcx : unitBallCenter b = x := (cayleyTree_connected k).dist_eq_zero_iff.mp (by omega)
    exact Finset.mem_union_left _ (hcx ▸ hxS)
  · have hadj : (cayleyTree k).Adj x (unitBallCenter b) :=
      (SimpleGraph.dist_eq_one_iff_adj.mp h1).symm
    exact Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨x, hxS, mem_directNeighbors_iff.mpr hadj⟩)

/-- **Definition 7** (`arXiv:2303.03045`, Sec. 4): the relative Hamiltonian satisfies the Peierls
condition if there exists $\lambda > 0$ independent of $\sigma$ such that
$H(\sigma, \varphi) \ge \lambda |\partial(\sigma)|$ whenever $\varphi \in GS(H)$ and $\sigma$
coincides almost everywhere with $\varphi$. -/
def PeierlsCondition (k : ℕ) (J₁ J₂ α : ℝ) : Prop :=
  ∃ lam > 0, ∀ φ : CayleyGroup k → Bool, IsGroundState k J₁ J₂ α φ →
    ∀ σ : CayleyGroup k → Bool, {x : CayleyGroup k | σ x ≠ φ x}.Finite →
      lam * ((improperBalls k J₁ J₂ α σ).ncard : ℝ) ≤ competingRelativeHam k J₁ J₂ α σ φ

/-- Definitional unfolding of `PeierlsCondition`. -/
theorem peierlsCondition_def (k : ℕ) (J₁ J₂ α : ℝ) :
    PeierlsCondition k J₁ J₂ α =
      (∃ lam > 0, ∀ φ : CayleyGroup k → Bool, IsGroundState k J₁ J₂ α φ →
        ∀ σ : CayleyGroup k → Bool, {x : CayleyGroup k | σ x ≠ φ x}.Finite →
          lam * ((improperBalls k J₁ J₂ α σ).ncard : ℝ) ≤
            competingRelativeHam k J₁ J₂ α σ φ) := rfl

@[simp, grind =] theorem peierlsCondition_iff {k : ℕ} {J₁ J₂ α : ℝ} :
    PeierlsCondition k J₁ J₂ α ↔
      ∃ lam > 0, ∀ φ : CayleyGroup k → Bool, IsGroundState k J₁ J₂ α φ →
        ∀ σ : CayleyGroup k → Bool, {x : CayleyGroup k | σ x ≠ φ x}.Finite →
          lam * ((improperBalls k J₁ J₂ α σ).ncard : ℝ) ≤
            competingRelativeHam k J₁ J₂ α σ φ := Iff.rfl

/-- Peierls parameter region $\mathbf{P} = \mathrm{int}\, A_{+, 0} \cup \mathrm{int}\, A_{-, 0}$
for $k = 2$. -/
def peierlsParamSet : Set (ℝ × ℝ × ℝ) :=
  {J : ℝ × ℝ × ℝ | J.1 < 0 ∧ J.1 + 4 * J.2.1 < 0 ∧ J.2.2 ≠ 0}

/-- Definitional unfolding of `peierlsParamSet`. -/
theorem peierlsParamSet_def :
    peierlsParamSet = {J : ℝ × ℝ × ℝ | J.1 < 0 ∧ J.1 + 4 * J.2.1 < 0 ∧ J.2.2 ≠ 0} := rfl

@[simp, grind =] theorem mem_peierlsParamSet_iff {J : ℝ × ℝ × ℝ} :
    J ∈ peierlsParamSet ↔ J.1 < 0 ∧ J.1 + 4 * J.2.1 < 0 ∧ J.2.2 ≠ 0 := Iff.rfl

private lemma interior_paramRegion_two_zero_eq (s : Bool) :
    interior (paramRegion 2 s 0) =
      {J : ℝ × ℝ × ℝ | J.1 < 0 ∧ J.1 + 4 * J.2.1 < 0 ∧
        (if s then J.2.2 < 0 else 0 < J.2.2)} := by
  ext J
  constructor
  · intro hJ
    have hnhds : paramRegion 2 s 0 ∈ nhds J := mem_interior_iff_mem_nhds.mp hJ
    have hev₁ : ∀ᶠ t : ℝ in nhds 0, (J.1 + t, J.2.1, J.2.2) ∈ paramRegion 2 s 0 :=
      ((continuous_const.add continuous_id).prodMk continuous_const).continuousAt.tendsto
        (by simpa using hnhds)
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp hev₁
    have ht₁ := hball₁ (y := δ₁ / 2)
      (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ₁)]; linarith)
    have h1 : J.1 < 0 := by
      cases s
      · rw [paramRegion_two_false_zero] at ht₁; linarith
      · rw [paramRegion_two_true_zero] at ht₁; linarith
    have hev₂ : ∀ᶠ t : ℝ in nhds 0, (J.1, J.2.1 + t, J.2.2) ∈ paramRegion 2 s 0 :=
      (continuous_const.prodMk ((continuous_const.add continuous_id).prodMk
        continuous_const)).continuousAt.tendsto (by simpa using hnhds)
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.mp hev₂
    have ht₂ := hball₂ (y := δ₂ / 2)
      (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ₂)]; linarith)
    have h2 : J.1 + 4 * J.2.1 < 0 := by
      cases s
      · rw [paramRegion_two_false_zero] at ht₂; linarith
      · rw [paramRegion_two_true_zero] at ht₂; linarith
    have hev₃ : ∀ᶠ t : ℝ in nhds 0, (J.1, J.2.1, J.2.2 + t) ∈ paramRegion 2 s 0 :=
      (continuous_const.prodMk (continuous_const.prodMk
        (continuous_const.add continuous_id))).continuousAt.tendsto (by simpa using hnhds)
    obtain ⟨δ₃, hδ₃, hball₃⟩ := Metric.eventually_nhds_iff.mp hev₃
    refine ⟨h1, h2, ?_⟩
    cases s
    · have ht₃ := hball₃ (y := -(δ₃ / 2))
        (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hδ₃)]; linarith)
      rw [paramRegion_two_false_zero] at ht₃
      simp only [Bool.false_eq_true, ↓reduceIte]
      linarith [ht₃.2.2]
    · have ht₃ := hball₃ (y := δ₃ / 2)
        (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ₃)]; linarith)
      rw [paramRegion_two_true_zero] at ht₃
      simp only [↓reduceIte]
      linarith [ht₃.2.2]
  · intro hJ
    let U : Set (ℝ × ℝ × ℝ) :=
      {p : ℝ × ℝ × ℝ | p.1 < 0} ∩
        ({p : ℝ × ℝ × ℝ | p.1 + 4 * p.2.1 < 0} ∩
          {p : ℝ × ℝ × ℝ | if s then p.2.2 < 0 else 0 < p.2.2})
    have hUopen : IsOpen U := by
      refine (isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt (continuous_fst.add (continuous_const.mul
          (continuous_fst.comp continuous_snd))) continuous_const).inter ?_)
      cases s
      · simpa using isOpen_lt continuous_const (continuous_snd.comp continuous_snd)
      · simpa using isOpen_lt (continuous_snd.comp continuous_snd) continuous_const
    have hUsub : U ⊆ paramRegion 2 s 0 := by
      intro p hp
      cases s
      · exact paramRegion_two_false_zero.mpr ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
      · exact paramRegion_two_true_zero.mpr ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
    exact interior_maximal hUsub hUopen (by simpa [U] using hJ)

/-- Equivalence between `peierlsParamSet` and $\mathrm{int}\, A_{+, 0} \cup \mathrm{int}\, A_{-, 0}$
(`main.tex` line 490–491). -/
theorem peierlsParamSet_eq_interior_union :
    interior (paramRegion 2 true 0) ∪ interior (paramRegion 2 false 0) = peierlsParamSet := by
  rw [interior_paramRegion_two_zero_eq true, interior_paramRegion_two_zero_eq false]
  ext J
  simp only [Set.mem_union, Set.mem_ofPred_eq, Bool.false_eq_true, ↓reduceIte,
    mem_peierlsParamSet_iff]
  constructor
  · rintro (⟨h1, h2, hα⟩ | ⟨h1, h2, hα⟩)
    · exact ⟨h1, h2, hα.ne⟩
    · exact ⟨h1, h2, hα.ne'⟩
  · rintro ⟨h1, h2, hα⟩
    rcases lt_or_gt_of_ne hα with hlt | hgt
    · exact Or.inl ⟨h1, h2, hlt⟩
    · exact Or.inr ⟨h1, h2, hgt⟩

/-- Set of all $2(k + 2)$ unit-ball energy values $\mathbf{U} = \{U_{\pm, i}\}$. -/
noncomputable def energyLevelFinset (k : ℕ) (J₁ J₂ α : ℝ) : Finset ℝ :=
  (Finset.univ : Finset (Bool × Fin (k + 2))).image
    fun p ↦ energyLevel k J₁ J₂ α p.1 p.2.1

/-- Definitional unfolding of `energyLevelFinset`. -/
theorem energyLevelFinset_def (k : ℕ) (J₁ J₂ α : ℝ) :
    energyLevelFinset k J₁ J₂ α =
      (Finset.univ : Finset (Bool × Fin (k + 2))).image
        fun p ↦ energyLevel k J₁ J₂ α p.1 p.2.1 := rfl

@[simp, grind =] theorem mem_energyLevelFinset_iff {k : ℕ} {J₁ J₂ α u : ℝ} :
    u ∈ energyLevelFinset k J₁ J₂ α ↔
      ∃ (s : Bool) (i : ℕ), i ≤ k + 1 ∧ energyLevel k J₁ J₂ α s i = u := by
  simp only [energyLevelFinset_def, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨s, ⟨i, hi⟩, rfl⟩
    exact ⟨s, i, by omega, rfl⟩
  · rintro ⟨s, i, hi, rfl⟩
    exact ⟨s, ⟨i, by omega⟩, rfl⟩

/-- Spectral gap $\lambda_0 = \min (\mathbf{U} \setminus \{U^{\min}\}) - U^{\min}$ (Eq. 17),
totalized to $0$ when all energy levels coincide. -/
noncomputable def peierlsGap (k : ℕ) (J₁ J₂ α : ℝ) : ℝ := by
  classical
  let S := (energyLevelFinset k J₁ J₂ α).erase (minEnergyLevel k J₁ J₂ α)
  exact if h : S.Nonempty then S.min' h - minEnergyLevel k J₁ J₂ α else 0

/-- Definitional unfolding of `peierlsGap`. -/
theorem peierlsGap_def (k : ℕ) (J₁ J₂ α : ℝ) :
    peierlsGap k J₁ J₂ α = by
      classical
      let S := (energyLevelFinset k J₁ J₂ α).erase (minEnergyLevel k J₁ J₂ α)
      exact if h : S.Nonempty then S.min' h - minEnergyLevel k J₁ J₂ α else 0 := rfl

/-- Every `energyLevel` strictly exceeding `minEnergyLevel` bounds `peierlsGap` from above. -/
theorem peierlsGap_le_sub {k : ℕ} {J₁ J₂ α : ℝ} {s : Bool} {i : ℕ} (hi : i ≤ k + 1)
    (hne : energyLevel k J₁ J₂ α s i ≠ minEnergyLevel k J₁ J₂ α) :
    peierlsGap k J₁ J₂ α ≤ energyLevel k J₁ J₂ α s i - minEnergyLevel k J₁ J₂ α := by
  classical
  let S := (energyLevelFinset k J₁ J₂ α).erase (minEnergyLevel k J₁ J₂ α)
  have hmem : energyLevel k J₁ J₂ α s i ∈ S :=
    Finset.mem_erase.mpr ⟨hne, mem_energyLevelFinset_iff.mpr ⟨s, i, hi, rfl⟩⟩
  have hS : S.Nonempty := ⟨_, hmem⟩
  change (if h : S.Nonempty then S.min' h - minEnergyLevel k J₁ J₂ α else 0) ≤ _
  rw [dite_eq_left hS]
  exact sub_le_sub_right (Finset.min'_le S _ hmem) _

private lemma minEnergyLevel_lt_of_peierls {k : ℕ} {J₁ J₂ α : ℝ} (hJ1 : J₁ < 0)
    (hJ12 : J₁ + 2 * (k : ℝ) * J₂ < 0) (hα : α ≠ 0) {s : Bool} {i : ℕ} (hi : i ≤ k + 1)
    (hne : (s, i) ≠ (decide (α < 0), 0)) :
    minEnergyLevel k J₁ J₂ α < energyLevel k J₁ J₂ α s i := by
  let s₀ : Bool := decide (α < 0)
  have hmin_eq : minEnergyLevel k J₁ J₂ α = energyLevel k J₁ J₂ α s₀ 0 := by
    have hmem : (J₁, J₂, α) ∈ paramRegion k s₀ 0 := by
      rw [mem_paramRegion_zero_iff]
      refine ⟨hJ1.le, hJ12.le, ?_⟩
      by_cases hα_neg : α < 0
      · simp only [s₀, decide_eq_true hα_neg, ↓reduceIte]
        exact hα_neg.le
      · simp only [s₀, decide_eq_false hα_neg, Bool.false_eq_true, ↓reduceIte]
        exact not_lt.mp hα_neg
    exact (mem_paramRegion_iff.mp hmem).symm
  rw [hmin_eq]
  have hs₀_pos : 0 < -(isingSpin s₀ * α) := by
    by_cases hα_neg : α < 0
    · simp only [s₀, decide_eq_true hα_neg, isingSpin_true, one_mul]
      linarith
    · simp only [s₀, decide_eq_false hα_neg, isingSpin_false, neg_one_mul, neg_neg]
      exact lt_of_le_of_ne (not_lt.mp hα_neg) hα.symm
  have hstep : ∀ {j : ℕ}, 1 ≤ j → j ≤ k + 1 →
      energyLevel k J₁ J₂ α s₀ 0 < energyLevel k J₁ J₂ α s₀ j := fun {j} hj1 hjk ↦ by
    have hdiff : energyLevel k J₁ J₂ α s₀ j - energyLevel k J₁ J₂ α s₀ 0 =
        (j : ℝ) * (-J₁ + 2 * ((j : ℝ) - k - 1) * J₂) := by
      simp only [energyLevel_def]; ring
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
    have hj1r : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have hjk_r : (j : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hjk
    have hfac : 0 < -J₁ + 2 * ((j : ℝ) - k - 1) * J₂ := by
      by_cases hJ2 : 0 ≤ J₂
      · nlinarith
      · have hJ2_le : J₂ ≤ 0 := by linarith
        nlinarith [show (j : ℝ) - k - 1 ≤ 0 by linarith]
    linarith [mul_pos hj_pos hfac]
  by_cases hs : s = s₀
  · have hi0 : i ≠ 0 := fun h0 ↦ hne (Prod.ext hs h0)
    subst hs
    exact hstep (Nat.pos_of_ne_zero hi0) hi
  · have hbool : ∀ a b : Bool, a ≠ b → a = !b := by decide
    have hnot : s = !s₀ := hbool s s₀ hs
    subst hnot
    have hflip : energyLevel k J₁ J₂ α s₀ i < energyLevel k J₁ J₂ α (!s₀) i := by
      simp only [energyLevel_def, isingSpin_not]; linarith
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · exact hflip
    · exact (hstep hipos hi).trans hflip

/-- Strict positivity $\lambda_0 > 0$ of the Peierls spectral gap on the Peierls parameter
domain. -/
theorem peierlsGap_pos {k : ℕ} {J₁ J₂ α : ℝ} (hJ1 : J₁ < 0)
    (hJ12 : J₁ + 2 * (k : ℝ) * J₂ < 0) (hα : α ≠ 0) :
    0 < peierlsGap k J₁ J₂ α := by
  classical
  let s₀ : Bool := decide (α < 0)
  let S := (energyLevelFinset k J₁ J₂ α).erase (minEnergyLevel k J₁ J₂ α)
  have hlt : minEnergyLevel k J₁ J₂ α < energyLevel k J₁ J₂ α (!s₀) 0 :=
    minEnergyLevel_lt_of_peierls hJ1 hJ12 hα (Nat.zero_le _) (by
      intro h
      have hs := congrArg Prod.fst h
      exact Bool.not_ne_self s₀ hs)
  have hmem : energyLevel k J₁ J₂ α (!s₀) 0 ∈ S :=
    Finset.mem_erase.mpr
      ⟨hlt.ne', mem_energyLevelFinset_iff.mpr ⟨!s₀, 0, Nat.zero_le _, rfl⟩⟩
  have hS : S.Nonempty := ⟨_, hmem⟩
  change 0 < if h : S.Nonempty then S.min' h - minEnergyLevel k J₁ J₂ α else 0
  rw [dite_eq_left hS, sub_pos]
  obtain ⟨s, i, hi, hu⟩ :=
    mem_energyLevelFinset_iff.mp (Finset.mem_erase.mp (Finset.min'_mem S hS)).2
  have hne : S.min' hS ≠ minEnergyLevel k J₁ J₂ α :=
    (Finset.mem_erase.mp (Finset.min'_mem S hS)).1
  have hle : minEnergyLevel k J₁ J₂ α ≤ S.min' hS := by
    rw [← hu]
    exact minEnergyLevel_le k J₁ J₂ α s hi
  exact lt_of_le_of_ne hle hne.symm

/-- Lower bound $U(\sigma_b) - U(\varphi_b) \ge \lambda_0$ on any improper unit ball $b$ when
parameters lie in the Peierls region and $\varphi \in GS(H)$. -/
theorem peierlsGap_le_constFieldBallEnergy_sub {k : ℕ} {J₁ J₂ α : ℝ} (hJ1 : J₁ < 0)
    (hJ12 : J₁ + 2 * (k : ℝ) * J₂ < 0) (hα : α ≠ 0) {σ φ : CayleyGroup k → Bool}
    (hgs : IsGroundState k J₁ J₂ α φ) {b : unitBallSet k}
    (hb : b ∈ improperBalls k J₁ J₂ α σ) :
    peierlsGap k J₁ J₂ α ≤
      constFieldBallEnergy k J₁ J₂ α σ (unitBallCenter b) -
        constFieldBallEnergy k J₁ J₂ α φ (unitBallCenter b) := by
  let s₀ : Bool := decide (α < 0)
  have hgs_eq : φ = fun _ ↦ s₀ := by
    rcases (isGroundState_iff_of_ne_zero hα).mp hgs with ⟨rfl, hmem⟩ | ⟨rfl, hmem⟩
    · rw [mem_paramRegion_iff, energyLevel_eq_minEnergyLevel_iff (Nat.zero_le _)] at hmem
      have hflip := hmem false 0 (Nat.zero_le _)
      simp only [energyLevel_def, isingSpin_true, isingSpin_false, one_mul, neg_one_mul] at hflip
      have hs0 : s₀ = true := decide_eq_true (lt_of_le_of_ne (by linarith) hα)
      simp [hs0]
    · rw [mem_paramRegion_iff, energyLevel_eq_minEnergyLevel_iff (Nat.zero_le _)] at hmem
      have hflip := hmem true 0 (Nat.zero_le _)
      simp only [energyLevel_def, isingSpin_true, isingSpin_false, one_mul, neg_one_mul] at hflip
      have hs0 : s₀ = false := decide_eq_false (not_lt.mpr (by linarith))
      simp [hs0]
  obtain ⟨x, hxb, hxne⟩ := (mem_improperBalls_iff.mp hb) φ hgs
  rw [hgs_eq] at hxne
  have hmin_lt : minEnergyLevel k J₁ J₂ α <
      constFieldBallEnergy k J₁ J₂ α σ (unitBallCenter b) := by
    rw [constFieldBallEnergy_eq_energyLevel]
    refine minEnergyLevel_lt_of_peierls hJ1 hJ12 hα (flippedNeighborCount_le k σ _) ?_
    intro hpair
    have hc : σ (unitBallCenter b) = s₀ := congrArg Prod.fst hpair
    have hcnt : flippedNeighborCount k σ (unitBallCenter b) = 0 := congrArg Prod.snd hpair
    rw [← unitBall_unitBallCenter b, unitBall_def, Finset.mem_insert] at hxb
    rcases hxb with rfl | hmem
    · exact hxne hc
    · rw [flippedNeighborCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcnt
      have hcx : σ x = s₀ := by simpa [hc] using hcnt hmem
      exact hxne hcx
  rw [hgs (unitBallCenter b), constFieldBallEnergy_eq_energyLevel]
  exact peierlsGap_le_sub (flippedNeighborCount_le k σ _) (by
    rw [← constFieldBallEnergy_eq_energyLevel]; exact hmin_lt.ne')

/-- General-$k$ Peierls condition theorem: if $J_1 < 0$, $J_1 + 2kJ_2 < 0$, and $\alpha \ne 0$,
then the relative Hamiltonian (2) satisfies the Peierls condition with constant `peierlsGap`. -/
theorem theorem6_peierls_condition_general {k : ℕ} {J₁ J₂ α : ℝ} (hJ1 : J₁ < 0)
    (hJ12 : J₁ + 2 * (k : ℝ) * J₂ < 0) (hα : α ≠ 0) :
    PeierlsCondition k J₁ J₂ α := by
  classical
  refine ⟨peierlsGap k J₁ J₂ α, peierlsGap_pos hJ1 hJ12 hα, fun φ hgs σ hfin ↦ ?_⟩
  have hfin_balls : (improperBalls k J₁ J₂ α σ).Finite := improperBalls_finite hgs hfin
  let B : Finset (unitBallSet k) := hfin_balls.toFinset
  let g : CayleyGroup k → ℝ := fun c ↦
    constFieldBallEnergy k J₁ J₂ α σ c - constFieldBallEnergy k J₁ J₂ α φ c
  have hg_nonneg : ∀ c : CayleyGroup k, 0 ≤ g c := fun c ↦ by
    dsimp only [g]
    rw [hgs c, sub_nonneg, constFieldBallEnergy_eq_energyLevel]
    exact minEnergyLevel_le k J₁ J₂ α (σ c) (flippedNeighborCount_le k σ c)
  have hinj : Set.InjOn unitBallCenter (B : Set (unitBallSet k)) := fun b₁ _ b₂ _ heq ↦
    Subtype.ext (by rw [← unitBall_unitBallCenter b₁, ← unitBall_unitBallCenter b₂, heq])
  have hsupp_fin : (Function.support g).Finite := by
    let S : Finset (CayleyGroup k) := hfin.toFinset
    let K : Finset (CayleyGroup k) := S ∪ S.biUnion (directNeighbors k)
    refine (K.finite_toSet).subset fun c hc ↦ ?_
    by_contra hcK
    refine hc ?_
    have hc_not_imp : (⟨unitBall k c, c, rfl⟩ : unitBallSet k) ∉ improperBalls k J₁ J₂ α σ := by
      intro himp
      obtain ⟨x, hxmem, hxne⟩ := (mem_improperBalls_iff.mp himp) φ hgs
      have hxS : x ∈ S := hfin.mem_toFinset.mpr hxne
      rw [mem_unitBall_iff] at hxmem
      rcases Nat.lt_or_eq_of_le hxmem with h0 | h1
      · have hcx : c = x := (cayleyTree_connected k).dist_eq_zero_iff.mp (by omega)
        exact hcK (Finset.mem_union_left _ (hcx ▸ hxS))
      · exact hcK (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hxS,
          mem_directNeighbors_iff.mpr (SimpleGraph.dist_eq_one_iff_adj.mp h1).symm⟩))
    have hall : ∀ x ∈ unitBall k c, σ x = φ x := fun x hx ↦ by
      by_contra hne
      refine hc_not_imp (mem_improperBalls_iff.mpr fun φ' hgs' ↦ ?_)
      have hφeq : φ' = φ := by
        rcases (isGroundState_iff_of_ne_zero hα).mp hgs with ⟨rfl, hm1⟩ | ⟨rfl, hm1⟩ <;>
          rcases (isGroundState_iff_of_ne_zero hα).mp hgs' with ⟨rfl, hm2⟩ | ⟨rfl, hm2⟩
        · rfl
        · exact absurd (paramRegion_true_inter_false_subset_alpha_zero (k := k)
            (Nat.zero_le _) (Nat.zero_le _) ⟨hm1, hm2⟩) hα
        · exact absurd (paramRegion_true_inter_false_subset_alpha_zero (k := k)
            (Nat.zero_le _) (Nat.zero_le _) ⟨hm2, hm1⟩) hα
        · rfl
      exact ⟨x, hx, hφeq ▸ hne⟩
    have hcnt : flippedNeighborCount k σ c = flippedNeighborCount k φ c := by
      simp only [flippedNeighborCount_def]
      congr 1
      refine Finset.filter_congr fun x hx ↦ ?_
      rw [hall x (Finset.mem_insert_of_mem hx), hall c (self_mem_unitBall k c)]
    simp only [g, constFieldBallEnergy_eq_energyLevel, hall c (self_mem_unitBall k c), hcnt,
      sub_self]
  have hsum_ge : ∑ b ∈ B, g (unitBallCenter b) ≤ ∑ᶠ c : CayleyGroup k, g c := by
    rw [← Finset.sum_image (f := g) (g := unitBallCenter) hinj,
      finsum_eq_sum_of_support_subset _ hsupp_fin.coe_toFinset.symm.subset]
    have hsub : B.image unitBallCenter ⊆ hsupp_fin.toFinset ∪ B.image unitBallCenter :=
      Finset.subset_union_right
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun c _ _ ↦ hg_nonneg c
    refine hle.trans_eq ?_
    refine (Finset.sum_subset Finset.subset_union_left fun c _ hc_not ↦ ?_).symm
    by_contra hne
    exact hc_not (hsupp_fin.mem_toFinset.mpr hne)
  have hterm : ∑ _b ∈ B, peierlsGap k J₁ J₂ α ≤ ∑ b ∈ B, g (unitBallCenter b) :=
    Finset.sum_le_sum fun b hb ↦ peierlsGap_le_constFieldBallEnergy_sub hJ1 hJ12 hα hgs
      (hfin_balls.mem_toFinset.mp hb)
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm, ← Set.ncard_eq_toFinset_card _ hfin_balls]
    at hterm
  rw [competingRelativeHam_eq_finsum_constFieldBallEnergy k J₁ J₂ α hfin]
  exact hterm.trans hsum_ge

/-- **Theorem 6** (`arXiv:2303.03045`, Sec. 4): if $(J_1, J_2, \alpha) \in \mathbf{P}$ then the
relative Hamiltonian for $k = 2$ satisfies the Peierls condition. -/
theorem theorem6_peierls_condition {J : ℝ × ℝ × ℝ} (hJ : J ∈ peierlsParamSet) :
    PeierlsCondition 2 J.1 J.2.1 J.2.2 := by
  rw [mem_peierlsParamSet_iff] at hJ
  exact theorem6_peierls_condition_general hJ.1 (by norm_num; exact hJ.2.1) hJ.2.2

/-- Intended-domain non-vacuity witness for Theorem 6 on $\Gamma^2$: at
$(-2, -1, -1) \in \mathbf{P}$, the Peierls gap is positive, `PeierlsCondition` holds, and
flipping the single root spin $1$ produces a finite perturbation with nonempty improper-ball
boundary and strictly positive relative energy. -/
theorem exists_peierlsCondition_intended_domain_witness :
    ((-2 : ℝ), -1, -1) ∈ peierlsParamSet ∧
      0 < peierlsGap 2 (-2) (-1) (-1) ∧
      PeierlsCondition 2 (-2) (-1) (-1) ∧
      ∃ σ : CayleyGroup 2 → Bool,
        {x : CayleyGroup 2 | σ x ≠ true}.Finite ∧
        0 < (improperBalls 2 (-2) (-1) (-1) σ).ncard ∧
        0 < competingRelativeHam 2 (-2) (-1) (-1) σ (fun _ ↦ true) := by
  classical
  have hmem : ((-2 : ℝ), -1, -1) ∈ peierlsParamSet := by
    rw [mem_peierlsParamSet_iff]
    dsimp only
    exact ⟨by norm_num, by norm_num, by norm_num⟩
  have hgap : 0 < peierlsGap 2 (-2) (-1) (-1) :=
    peierlsGap_pos (by norm_num) (by norm_num) (by norm_num)
  have hpc : PeierlsCondition 2 (-2) (-1) (-1) := theorem6_peierls_condition hmem
  refine ⟨hmem, hgap, hpc, ?_⟩
  let σ : CayleyGroup 2 → Bool := fun x ↦ decide (x ≠ 1)
  have hfin : {x : CayleyGroup 2 | σ x ≠ true}.Finite := by
    have hset : {x : CayleyGroup 2 | σ x ≠ true} = {1} := by
      ext x
      simp [σ]
    rw [hset]
    exact Set.finite_singleton 1
  have hgs_true : IsGroundState 2 (-2) (-1) (-1) (fun _ ↦ true) := by
    rw [const_true_isGroundState_iff, paramRegion_two_true_zero]
    dsimp only
    exact ⟨by norm_num, by norm_num, by norm_num⟩
  have hb₁ : (⟨unitBall 2 1, 1, rfl⟩ : unitBallSet 2) ∈ improperBalls 2 (-2) (-1) (-1) σ := by
    rw [mem_improperBalls_iff, isImproperBall_iff]
    intro φ hφ
    rcases (isGroundState_iff_of_ne_zero (by norm_num : (-1 : ℝ) ≠ 0)).mp hφ with
      ⟨rfl, _⟩ | ⟨_, hfalse⟩
    · refine ⟨1, self_mem_unitBall 2 1, ?_⟩
      simp [σ]
    · rw [paramRegion_two_false_zero] at hfalse
      dsimp only at hfalse
      linarith [hfalse.2.2]
  have hfin_balls : (improperBalls 2 (-2) (-1) (-1) σ).Finite :=
    improperBalls_finite hgs_true hfin
  have hcard_pos : 0 < (improperBalls 2 (-2) (-1) (-1) σ).ncard :=
    (Set.ncard_pos hfin_balls).mpr ⟨_, hb₁⟩
  obtain ⟨lam, hlam_pos, hbound⟩ := peierlsCondition_iff.mp hpc
  have hham_pos : 0 < competingRelativeHam 2 (-2) (-1) (-1) σ (fun _ ↦ true) := by
    have hle := hbound (fun _ ↦ true) hgs_true σ hfin
    have hcard_r : (0 : ℝ) < ((improperBalls 2 (-2) (-1) (-1) σ).ncard : ℝ) := by
      exact_mod_cast hcard_pos
    exact lt_of_lt_of_le (mul_pos hlam_pos hcard_r) hle
  exact ⟨σ, hfin, hcard_pos, hham_pos⟩

end PeierlsCondition

section ConditionalHamiltonianAndBoundary

/-- Centers of unit balls intersecting a finite domain $\Lambda \subseteq G_k$. -/
def ballDomainCenters (k : ℕ) (Λ : Finset (CayleyGroup k)) : Finset (CayleyGroup k) :=
  Λ ∪ Λ.biUnion (directNeighbors k)

/-- Definitional unfolding of `ballDomainCenters`. -/
theorem ballDomainCenters_def (k : ℕ) (Λ : Finset (CayleyGroup k)) :
    ballDomainCenters k Λ = Λ ∪ Λ.biUnion (directNeighbors k) := rfl

@[simp, grind =] theorem mem_ballDomainCenters_iff {k : ℕ} {Λ : Finset (CayleyGroup k)}
    {c : CayleyGroup k} :
    c ∈ ballDomainCenters k Λ ↔ (unitBall k c ∩ Λ).Nonempty := by
  simp only [ballDomainCenters_def, Finset.mem_union, Finset.mem_biUnion, mem_directNeighbors_iff,
    Finset.Nonempty, Finset.mem_inter, mem_unitBall_iff]
  constructor
  · rintro (hc | ⟨x, hx, hadj⟩)
    · exact ⟨c, by simp, hc⟩
    · exact ⟨x, (SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm).le, hx⟩
  · rintro ⟨x, hle, hx⟩
    rcases Nat.lt_or_eq_of_le hle with h0 | h1
    · have heq : c = x := (cayleyTree_connected k).dist_eq_zero_iff.mp (by omega)
      exact Or.inl (heq ▸ hx)
    · exact Or.inr ⟨x, hx, (SimpleGraph.dist_eq_one_iff_adj.mp h1).symm⟩

/-- Finite collection $M_\Lambda = \{b \in M : b \cap \Lambda \neq \emptyset\}$ of unit balls
intersecting $\Lambda$. -/
noncomputable def ballDomain (k : ℕ) (Λ : Finset (CayleyGroup k)) : Finset (unitBallSet k) := by
  classical exact (ballDomainCenters k Λ).image fun c ↦ (⟨unitBall k c, c, rfl⟩ : unitBallSet k)

@[simp, grind =] theorem mem_ballDomain_iff {k : ℕ} {Λ : Finset (CayleyGroup k)}
    {b : unitBallSet k} :
    b ∈ ballDomain k Λ ↔ (b.1 ∩ Λ).Nonempty := by
  classical
  simp only [ballDomain, Finset.mem_image, mem_ballDomainCenters_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact hc
  · intro hb
    refine ⟨unitBallCenter b, ?_, Subtype.ext (unitBall_unitBallCenter b)⟩
    rwa [unitBall_unitBallCenter]

/-- Image representation of `ballDomain` for an arbitrary `DecidableEq` instance. -/
theorem ballDomain_eq_image (k : ℕ) (Λ : Finset (CayleyGroup k))
    [DecidableEq (unitBallSet k)] :
    ballDomain k Λ =
      (ballDomainCenters k Λ).image fun c ↦ (⟨unitBall k c, c, rfl⟩ : unitBallSet k) := by
  ext b
  rw [mem_ballDomain_iff, Finset.mem_image]
  simp only [mem_ballDomainCenters_iff]
  constructor
  · intro hb
    refine ⟨unitBallCenter b, ?_, Subtype.ext (unitBall_unitBallCenter b)⟩
    rwa [unitBall_unitBallCenter]
  · rintro ⟨c, hc, rfl⟩
    exact hc

/-- Monotonicity of `ballDomain` under subset inclusion. -/
theorem ballDomain_mono {k : ℕ} {Λ₁ Λ₂ : Finset (CayleyGroup k)} (h : Λ₁ ⊆ Λ₂) :
    ballDomain k Λ₁ ⊆ ballDomain k Λ₂ := by
  intro b hb
  rw [mem_ballDomain_iff] at hb ⊢
  obtain ⟨x, hx⟩ := hb
  rw [Finset.mem_inter] at hx
  exact ⟨x, Finset.mem_inter.mpr ⟨hx.1, h hx.2⟩⟩

/-- Conditional Hamiltonian (Eq. 18) on finite volume $\Lambda$ with boundary configuration
$\omega$: $H(\sigma_\Lambda \mid \omega_{\Lambda'}) = \sum_{b \in M_\Lambda} U(\sigma_b)$. -/
noncomputable def condHam (k : ℕ) (J₁ J₂ α : ℝ) (Λ : Finset (CayleyGroup k))
    (σ ω : CayleyGroup k → Bool) : ℝ :=
  ∑ b ∈ ballDomain k Λ,
    constFieldBallEnergy k J₁ J₂ α (spliceConfig Λ σ ω) (unitBallCenter b)

/-- Definitional unfolding of `condHam`. -/
theorem condHam_def (k : ℕ) (J₁ J₂ α : ℝ) (Λ : Finset (CayleyGroup k))
    (σ ω : CayleyGroup k → Bool) :
    condHam k J₁ J₂ α Λ σ ω =
      ∑ b ∈ ballDomain k Λ,
        constFieldBallEnergy k J₁ J₂ α (spliceConfig Λ σ ω) (unitBallCenter b) := rfl

/-- For $k \ge 1$, `condHam` equals the sum over `ballDomainCenters k Λ`. -/
theorem condHam_eq_sum_ballDomainCenters {k : ℕ} (hk : 1 ≤ k) (J₁ J₂ α : ℝ)
    (Λ : Finset (CayleyGroup k)) (σ ω : CayleyGroup k → Bool) :
    condHam k J₁ J₂ α Λ σ ω =
      ∑ c ∈ ballDomainCenters k Λ,
        constFieldBallEnergy k J₁ J₂ α (spliceConfig Λ σ ω) c := by
  classical
  rw [condHam_def, ballDomain_eq_image, Finset.sum_image]
  · refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [unitBallCenter_unitBall hk]
  · intro c₁ _ c₂ _ h
    exact unitBall_injective hk (congrArg Subtype.val h)

/-- Extension of a finite-ball configuration $\sigma_{V_n} : V_n \to \mathrm{Bool}$ to $G_k$ by $+1$
outside $V_n$. -/
def extendPlusConfig (k n : ℕ) (σ : cayleyBall k n → Bool) (x : CayleyGroup k) : Bool :=
  if hx : x ∈ cayleyBall k n then σ ⟨x, hx⟩ else true

/-- Definitional unfolding of `extendPlusConfig`. -/
theorem extendPlusConfig_def (k n : ℕ) (σ : cayleyBall k n → Bool) (x : CayleyGroup k) :
    extendPlusConfig k n σ x = if hx : x ∈ cayleyBall k n then σ ⟨x, hx⟩ else true := rfl

@[simp, grind =] theorem extendPlusConfig_of_mem {k n : ℕ} (σ : cayleyBall k n → Bool)
    {x : CayleyGroup k} (hx : x ∈ cayleyBall k n) :
    extendPlusConfig k n σ x = σ ⟨x, hx⟩ := by
  rw [extendPlusConfig_def, dite_eq_left hx]

@[simp, grind =] theorem extendPlusConfig_of_notMem {k n : ℕ} (σ : cayleyBall k n → Bool)
    {x : CayleyGroup k} (hx : x ∉ cayleyBall k n) :
    extendPlusConfig k n σ x = true := by
  rw [extendPlusConfig_def, dite_eq_right hx]

/-- `extendPlusConfig k n` is injective. -/
theorem extendPlusConfig_injective (k n : ℕ) :
    Function.Injective (extendPlusConfig k n) := by
  intro σ₁ σ₂ heq
  ext ⟨x, hx⟩
  have h := congrFun heq x
  simpa [hx] using h

/-- Splicing a global configuration $\sigma$ inside $V_n$ with $+1$ outside $V_n$. -/
noncomputable def plusBallConfig (k n : ℕ) (σ : CayleyGroup k → Bool) :
    CayleyGroup k → Bool :=
  spliceConfig (cayleyBall k n) σ (fun _ ↦ true)

/-- Definitional unfolding of `plusBallConfig`. -/
theorem plusBallConfig_def (k n : ℕ) (σ : CayleyGroup k → Bool) :
    plusBallConfig k n σ = spliceConfig (cayleyBall k n) σ (fun _ ↦ true) := rfl

@[simp, grind =] theorem plusBallConfig_of_mem {k n : ℕ} (σ : CayleyGroup k → Bool)
    {x : CayleyGroup k} (hx : x ∈ cayleyBall k n) : plusBallConfig k n σ x = σ x :=
  spliceConfig_of_mem hx

@[simp, grind =] theorem plusBallConfig_of_notMem {k n : ℕ} (σ : CayleyGroup k → Bool)
    {x : CayleyGroup k} (hx : x ∉ cayleyBall k n) : plusBallConfig k n σ x = true :=
  spliceConfig_of_notMem hx

/-- Boundary subset $\partial_i^+(\sigma_n) = \{b \in M_{n+2} : \sigma_{n,b} \in \Omega_i\}$
(Sec. 5, `main.tex` line 536). -/
noncomputable def boundaryPlusBalls (k n : ℕ) (σ : CayleyGroup k → Bool) (i : ℕ) :
    Finset (unitBallSet k) := by
  classical
  exact (ballDomain k (cayleyBall k (n + 2))).filter fun b ↦
    σ (unitBallCenter b) = true ∧ flippedNeighborCount k σ (unitBallCenter b) = i

@[simp, grind =] theorem mem_boundaryPlusBalls_iff {k n i : ℕ} {σ : CayleyGroup k → Bool}
    {b : unitBallSet k} :
    b ∈ boundaryPlusBalls k n σ i ↔
      b ∈ ballDomain k (cayleyBall k (n + 2)) ∧
        σ (unitBallCenter b) = true ∧ flippedNeighborCount k σ (unitBallCenter b) = i := by
  classical simp [boundaryPlusBalls]

/-- Boundary subset $\partial_i^-(\sigma_n) = \{b \in M_{n+2} : \sigma_{n,b} \in \Omega_i^-\}$
(Sec. 5, `main.tex` line 537). -/
noncomputable def boundaryMinusBalls (k n : ℕ) (σ : CayleyGroup k → Bool) (i : ℕ) :
    Finset (unitBallSet k) := by
  classical
  exact (ballDomain k (cayleyBall k (n + 2))).filter fun b ↦
    σ (unitBallCenter b) = false ∧ flippedNeighborCount k σ (unitBallCenter b) = i

@[simp, grind =] theorem mem_boundaryMinusBalls_iff {k n i : ℕ} {σ : CayleyGroup k → Bool}
    {b : unitBallSet k} :
    b ∈ boundaryMinusBalls k n σ i ↔
      b ∈ ballDomain k (cayleyBall k (n + 2)) ∧
        σ (unitBallCenter b) = false ∧ flippedNeighborCount k σ (unitBallCenter b) = i := by
  classical simp [boundaryMinusBalls]

/-- If $\sigma \equiv +1$ outside $V_n$, any ball $b \in M \setminus M_n$ has
$\sigma_{b} \equiv +1$, hence center spin $+1$ and flipped count $0$. -/
theorem eq_true_on_unitBall_of_notMem_ballDomain {k n : ℕ} {σ : CayleyGroup k → Bool}
    (hplus : ∀ x ∉ cayleyBall k n, σ x = true) {b : unitBallSet k}
    (hb : b ∉ ballDomain k (cayleyBall k n)) :
    ∀ x ∈ b.1, σ x = true := by
  intro x hx
  apply hplus
  intro hxn
  exact hb (mem_ballDomain_iff.mpr ⟨x, Finset.mem_inter.mpr ⟨hx, hxn⟩⟩)

/-- If $\sigma \equiv +1$ outside $V_n$, then $\partial_i^+(\sigma) \subseteq M_n$ for $i \ge 1$.
-/
theorem boundaryPlusBalls_subset_ballDomain {k n i : ℕ} (hi : 1 ≤ i)
    {σ : CayleyGroup k → Bool} (hplus : ∀ x ∉ cayleyBall k n, σ x = true) :
    boundaryPlusBalls k n σ i ⊆ ballDomain k (cayleyBall k n) := by
  intro b hb
  by_contra hb_not
  have hall := eq_true_on_unitBall_of_notMem_ballDomain hplus hb_not
  have hc : σ (unitBallCenter b) = true :=
    hall _ (by rw [← unitBall_unitBallCenter b]; exact self_mem_unitBall k _)
  have hzero : flippedNeighborCount k σ (unitBallCenter b) = 0 := by
    rw [flippedNeighborCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx
    have hxb : x ∈ b.1 := by
      rw [← unitBall_unitBallCenter b]
      exact Finset.mem_insert_of_mem hx
    simp [hall x hxb, hc]
  have hi_eq := (mem_boundaryPlusBalls_iff.mp hb).2.2
  omega

/-- If $\sigma \equiv +1$ outside $V_n$, then $\partial_i^-(\sigma) \subseteq M_n$ for all $i$. -/
theorem boundaryMinusBalls_subset_ballDomain {k n i : ℕ}
    {σ : CayleyGroup k → Bool} (hplus : ∀ x ∉ cayleyBall k n, σ x = true) :
    boundaryMinusBalls k n σ i ⊆ ballDomain k (cayleyBall k n) := by
  intro b hb
  by_contra hb_not
  have hall := eq_true_on_unitBall_of_notMem_ballDomain hplus hb_not
  have hc : σ (unitBallCenter b) = true :=
    hall _ (by rw [← unitBall_unitBallCenter b]; exact self_mem_unitBall k _)
  have hf := (mem_boundaryMinusBalls_iff.mp hb).2.1
  simp [hc] at hf

end ConditionalHamiltonianAndBoundary

end Papers.arxiv_2303_03045
