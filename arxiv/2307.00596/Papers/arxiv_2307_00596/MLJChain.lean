module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giancarlo Benettin, Giuseppe Orsatti,
   Antonio Ponno, "On the role of the Integrable Toda model in one-dimensional molecular
   dynamics", arXiv:2307.00596 (v1), https://arxiv.org/abs/2307.00596v1, DOI:
   https://doi.org/10.1007/s10955-023-03147-x. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00596.FixedEndsChain
public import Papers.arxiv_2307_00596.GeneralizedTail
public import Papers.arxiv_2307_00596.HardCoreConvergence

/-!
# Canonical Hard-Core Toda Limit of Mie–Lennard–Jones Particle Chains

Integration module for Giancarlo Benettin, Giuseppe Orsatti, and Antonio Ponno, *On the role of the
integrable Toda model in one-dimensional molecular dynamics* (`arXiv:2307.00596v1`), Abstract and
Section 2.3. Combines the MLJ and generalized-tail normal-form theorems with the two-step symplectic
chain normalization to establish canonical equivalence and uniform `O(1 / n)` approximation of the
integrable Toda chain on bounded subsets of phase space, together with a concrete non-degenerate
`12`–`6` intended-domain witness.

## Main declarations

- **Integrable Toda and physical MLJ chain Hamiltonians**: `todaChainHamiltonian`,
  `mljChainHamiltonian`, `mljChainStep1Map`, `mljChainStep2Map`,
  `isCanonicalWithValence_mljChainNormalization`, `mljChainHamiltonian_canonical_mljNormalForm`,
  `hasDerivAt_mljChainNormalization_iff`.
- **Uniform `O(1 / n)` Toda chain approximation**:
  `exists_normalizedChainHamiltonian_mljNormalForm_sub_todaChain_le`,
  `bddAbove_abs_normalizedChainHamiltonian_mljNormalForm_sub_todaChain`,
  `sSup_abs_normalizedChainHamiltonian_mljNormalForm_sub_todaChain_isBigO`,
  `tendstoUniformlyOn_normalizedChainHamiltonian_mljNormalForm_todaChain`,
  `mlj_chain_canonical_toda_approximation`.
- **Generalized attractive-tail chain approximation**:
  `exists_normalizedChainHamiltonian_generalizedMlj_sub_todaChain_le`,
  `bddAbove_abs_normalizedChainHamiltonian_generalizedMlj_sub_todaChain`,
  `sSup_abs_normalizedChainHamiltonian_generalizedMlj_sub_todaChain_isBigO`,
  `tendstoUniformlyOn_normalizedChainHamiltonian_generalizedMlj_todaChain`,
  `generalizedMlj_chain_canonical_toda_approximation`.
- **Intended-domain witness**: `mlj_twelve_six_chain_intended_domain_witness`.

## Source correspondence (`role_of_toda.tex`, `arXiv:2307.00596v1`)

- Abstract and Section 1 (`Results, in short`, lines 124–133, 288–311): unified canonical
  equivalence and `O(1 / n)` Toda approximation of MLJ particle chains.
- Section 2.3 (, , lines 495–547): canonical completion of
  the normalization for standard and generalized-tail MLJ chains and `O(1 / n)` closeness to the
  Toda chain Hamiltonian.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2307_00596

section MLJChainIntegration

private lemma bddAbove_abs_image_of_inv_nat {α : Type*} {F : ℕ → α → ℝ} {G : α → ℝ} {S : Set α}
    (h : ∃ C > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ x ∈ S, |F n x - G x| ≤ C / (n : ℝ)) :
    ∀ᶠ n : ℕ in Filter.atTop, BddAbove ((fun x ↦ |F n x - G x|) '' S) := by
  obtain ⟨C, _, N₀, hN₀⟩ := h
  exact Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦ ⟨C / (n : ℝ), fun _ ⟨x, hx, hy⟩ ↦
    hy ▸ hN₀ n hn x hx⟩⟩

private lemma sSup_abs_image_isBigO_of_inv_nat {α : Type*} {F : ℕ → α → ℝ} {G : α → ℝ}
    {S : Set α} (hSne : S.Nonempty)
    (h : ∃ C > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ x ∈ S, |F n x - G x| ≤ C / (n : ℝ)) :
    (fun n : ℕ ↦ sSup ((fun x ↦ |F n x - G x|) '' S)) =O[Filter.atTop]
      (fun n : ℕ ↦ (1 : ℝ) / n) := by
  obtain ⟨C, _, N₀, hN₀⟩ := h
  refine Asymptotics.IsBigO.of_bound C (Filter.eventually_atTop.mpr ⟨max N₀ 1, fun n hn ↦ ?_⟩)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsup_le : sSup ((fun x ↦ |F n x - G x|) '' S) ≤ C / (n : ℝ) :=
    csSup_le (hSne.image _) fun _ ⟨x, hx, hy⟩ ↦ hy ▸ hN₀ n ((le_max_left _ _).trans hn) x hx
  obtain ⟨x₀, hx₀⟩ := hSne
  have hsup_nonneg : 0 ≤ sSup ((fun x ↦ |F n x - G x|) '' S) := (abs_nonneg _).trans
    (le_csSup ⟨C / (n : ℝ), fun _ ⟨x, hx, hy⟩ ↦ hy ▸ hN₀ n ((le_max_left _ _).trans hn) x hx⟩
      ⟨x₀, hx₀, rfl⟩)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hsup_nonneg,
    abs_of_pos (one_div_pos.mpr hn_pos)]; simpa [div_eq_mul_inv] using hsup_le

private lemma tendstoUniformlyOn_of_inv_nat {α : Type*} {F : ℕ → α → ℝ} {G : α → ℝ} {S : Set α}
    (h : ∃ C > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ x ∈ S, |F n x - G x| ≤ C / (n : ℝ)) :
    TendstoUniformlyOn F G Filter.atTop S := by
  obtain ⟨C, _, N₀, hN₀⟩ := h; rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε; obtain ⟨N₁, hN₁⟩ := exists_nat_gt (C / ε)
  refine Filter.eventually_atTop.mpr ⟨max N₀ (max N₁ 1), fun n hn x hx ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1 : C / ε < (n : ℝ) := hN₁.trans_le (Nat.cast_le.mpr (by omega))
  rw [Real.dist_eq, abs_sub_comm]; exact (hN₀ n ((le_max_left _ _).trans hn) x hx).trans_lt
    ((div_lt_iff₀ hn_pos).mpr (by linarith [(div_lt_iff₀ hε).mp h1]))


/-- The integrable normalized **Toda chain Hamiltonian** on `ChainPhaseSpace N`. -/
noncomputable def todaChainHamiltonian (lam : ℝ) (N : ℕ) (z : ChainPhaseSpace N) : ℝ :=
  normalizedChainHamiltonian (todaPotential lam) N z

theorem todaChainHamiltonian_def (lam : ℝ) (N : ℕ) (z : ChainPhaseSpace N) :
    todaChainHamiltonian lam N z = normalizedChainHamiltonian (todaPotential lam) N z := by rfl


/-- Fixed-ends nearest-neighbor chain Hamiltonian with Mie–Lennard–Jones pair potential
`\Phi_{nm}`. -/
noncomputable def mljChainHamiltonian (mass ε₀ a : ℝ) (n m N : ℕ)
    (z : ChainPhaseSpace N) : ℝ :=
  fixedEndsChainHamiltonian mass a (mljPotential ε₀ a n m) N z

theorem mljChainHamiltonian_def (mass ε₀ a : ℝ) (n m N : ℕ) (z : ChainPhaseSpace N) :
    mljChainHamiltonian mass ε₀ a n m N z =
      fixedEndsChainHamiltonian mass a (mljPotential ε₀ a n m) N z := by rfl

/-- Step 1 affine phase-space normalization specialized to `\Phi_{nm}`, using
`\Phi_{nm}''(a) = \varepsilon_0 m n / a^2`. -/
noncomputable def mljChainStep1Map (mass ε₀ a : ℝ) (n m N : ℕ) :
    ChainPhaseSpace N → ChainPhaseSpace N :=
  chainStep1Map mass a (iteratedDeriv 2 (mljPotential ε₀ a n m) a) N

theorem mljChainStep1Map_def (mass ε₀ a : ℝ) (n m N : ℕ) :
    mljChainStep1Map mass ε₀ a n m N =
      chainStep1Map mass a (iteratedDeriv 2 (mljPotential ε₀ a n m) a) N := by rfl

/-- Step 2 linear phase-space normalization specialized to `\Phi_{nm}`, with rescaling factor
`w = \lambda a^{-1} \Phi_{nm}''(a) / \Phi_{nm}'''(a) = -\lambda / (n + m + 3)`. -/
noncomputable def mljChainStep2Map (ε₀ a lam : ℝ) (n m N : ℕ) :
    ChainPhaseSpace N → ChainPhaseSpace N :=
  chainStep2Map
    (lam * a⁻¹ * iteratedDeriv 2 (mljPotential ε₀ a n m) a /
      iteratedDeriv 3 (mljPotential ε₀ a n m) a) N

theorem mljChainStep2Map_def (ε₀ a lam : ℝ) (n m N : ℕ) :
    mljChainStep2Map ε₀ a lam n m N =
      chainStep2Map
        (lam * a⁻¹ * iteratedDeriv 2 (mljPotential ε₀ a n m) a /
          iteratedDeriv 3 (mljPotential ε₀ a n m) a) N := by rfl

/-- Exact evaluation of the Step 2 rescaling parameter `w` for `\Phi_{nm}`:
`w = -\lambda / (n + m + 3)`. -/
theorem mljChainStep2_factor_eq {ε₀ a : ℝ} (hε₀ : ε₀ ≠ 0) (ha : a ≠ 0)
    (lam : ℝ) {n m : ℕ} (hm : 0 < m) (hmn : m < n) :
    lam * a⁻¹ * iteratedDeriv 2 (mljPotential ε₀ a n m) a /
        iteratedDeriv 3 (mljPotential ε₀ a n m) a =
      -(lam / ((n : ℝ) + m + 3)) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs_ne : (n : ℝ) + m + 3 ≠ 0 := by positivity
  rw [iteratedDeriv_two_mljPotential ε₀ ha hmn.ne,
    iteratedDeriv_three_mljPotential ε₀ ha hmn.ne]
  field_simp [hε₀, ha, hm_ne, hn_ne, hs_ne]

/-- `mljChainStep2Map` simplifies to uniform rescaling by `-\lambda / (n + m + 3)`. -/
theorem mljChainStep2Map_eq_chainStep2Map {ε₀ a : ℝ} (hε₀ : ε₀ ≠ 0) (ha : a ≠ 0)
    (lam : ℝ) {n m : ℕ} (hm : 0 < m) (hmn : m < n) (N : ℕ) :
    mljChainStep2Map ε₀ a lam n m N = chainStep2Map (-(lam / ((n : ℝ) + m + 3))) N := by
  rw [mljChainStep2Map_def, mljChainStep2_factor_eq hε₀ ha lam hm hmn]

/-- Step 1 of the MLJ chain normalization is canonical with valence
`a^2 √(mass * \Phi_{nm}''(a))`. -/
theorem isCanonicalWithValence_mljChainStep1Map (mass ε₀ a : ℝ) (n m N : ℕ) :
    IsCanonicalWithValence TauCeti.stdSymplecticForm TauCeti.stdSymplecticForm
      (a ^ 2 * Real.sqrt (mass * iteratedDeriv 2 (mljPotential ε₀ a n m) a))
      (mljChainStep1Map mass ε₀ a n m N) := by
  rw [mljChainStep1Map_def]
  exact isCanonicalWithValence_chainStep1Map mass a
    (iteratedDeriv 2 (mljPotential ε₀ a n m) a) N

/-- Step 2 of the MLJ chain normalization is canonical with valence
`(\lambda / (n + m + 3))^2`. -/
theorem isCanonicalWithValence_mljChainStep2Map {ε₀ a : ℝ} (hε₀ : ε₀ ≠ 0) (ha : a ≠ 0)
    (lam : ℝ) {n m : ℕ} (hm : 0 < m) (hmn : m < n) (N : ℕ) :
    IsCanonicalWithValence TauCeti.stdSymplecticForm TauCeti.stdSymplecticForm
      ((lam / ((n : ℝ) + m + 3)) ^ 2) (mljChainStep2Map ε₀ a lam n m N) := by
  rw [mljChainStep2Map_eq_chainStep2Map hε₀ ha lam hm hmn N]
  simpa [neg_sq] using isCanonicalWithValence_chainStep2Map (-(lam / ((n : ℝ) + m + 3))) N

/-- The composite two-step MLJ chain normalization is canonical with explicit valence
`(\lambda / (n + m + 3))^2 * (a^2 * √(mass * \Phi_{nm}''(a)))`. -/
theorem isCanonicalWithValence_mljChainNormalization {mass ε₀ a : ℝ} (hε₀ : ε₀ ≠ 0) (ha : a ≠ 0)
    (lam : ℝ) {n m : ℕ} (hm : 0 < m) (hmn : m < n) (N : ℕ) :
    IsCanonicalWithValence TauCeti.stdSymplecticForm TauCeti.stdSymplecticForm
      ((lam / ((n : ℝ) + m + 3)) ^ 2 *
        (a ^ 2 * Real.sqrt (mass * iteratedDeriv 2 (mljPotential ε₀ a n m) a)))
      (mljChainStep1Map mass ε₀ a n m N ∘ mljChainStep2Map ε₀ a lam n m N) := by
  rw [mljChainStep1Map_def, mljChainStep2Map_eq_chainStep2Map hε₀ ha lam hm hmn N]
  simpa [neg_sq] using isCanonicalWithValence_chainStep1Map_comp_chainStep2Map mass a
    (iteratedDeriv 2 (mljPotential ε₀ a n m) a) (-(lam / ((n : ℝ) + m + 3))) N

/-- **Exact MLJ Two-Step Chain Energy Identity.** Pulling back the physical fixed-ends MLJ chain
Hamiltonian along the two-step canonical map yields the normalized MLJ chain Hamiltonian up to the
exact scale factor and ground-state offset `-N * \varepsilon_0`. -/
theorem mljChainHamiltonian_canonical_mljNormalForm {mass ε₀ a lam : ℝ}
    (hmass : 0 < mass) (hε₀ : 0 < ε₀) (ha : 0 < a) (hlam : lam ≠ 0)
    {n m : ℕ} (hm : 0 < m) (hmn : m < n) (N : ℕ) (z : ChainPhaseSpace N) :
    mljChainHamiltonian mass ε₀ a n m N
        (mljChainStep1Map mass ε₀ a n m N (mljChainStep2Map ε₀ a lam n m N z)) =
      (ε₀ * (m : ℝ) * n * (lam / ((n : ℝ) + m + 3)) ^ 2) *
        normalizedChainHamiltonian (mljNormalForm lam n m) N z -
      (N : ℝ) * ε₀ := by
  have hf := isGenericMinimumAt_mljPotential hε₀ ha hm hmn
  rw [mljChainHamiltonian_def, mljChainStep1Map_def, mljChainStep2Map_def,
    fixedEndsChainHamiltonian_canonical_lambdaNormalForm N hf hmass ha.ne' hlam z,
    lambdaNormalForm_mljPotential hε₀.ne' ha.ne' hmn.ne,
    mljChainStep2_factor_eq hε₀.ne' ha.ne' lam hm hmn,
    iteratedDeriv_two_mljPotential ε₀ ha.ne' hmn.ne,
    mljPotential_apply_eq ε₀ ha.ne' hmn.ne]
  have ha_ne : a ≠ 0 := ha.ne'
  field_simp [ha_ne]
  ring

/-- **Collision-Free MLJ Chain Trajectory Equivalence.** Along any curve `\gamma` in normalized
phase space whose bond strains keep all physical bond lengths strictly positive
(`1 - \lambda (\zeta_{i+1} - \zeta_i) / (n + m + 3) > 0`), `\gamma` solves Hamilton's equations for
the normalized MLJ chain in time `\tau` if and only if its two-step canonical image solves
Hamilton's equations for `mljChainHamiltonian` in physical time
`t = √(mass / \Phi_{nm}''(a)) * \tau`. -/
theorem hasDerivAt_mljChainNormalization_iff {mass ε₀ a lam : ℝ}
    (hmass : 0 < mass) (hε₀ : 0 < ε₀) (ha : 0 < a) (hlam : lam ≠ 0)
    {n m : ℕ} (hm : 0 < m) (hmn : m < n) (N : ℕ) (γ : ℝ → ChainPhaseSpace N)
    (hpos : ∀ τ (i : Fin N),
      0 < 1 - lam * (extendZeroEnds N (γ τ).1 i.succ - extendZeroEnds N (γ τ).1 i.castSucc) /
        ((n : ℝ) + m + 3)) :
    (∀ τ, HasDerivAt γ
        (TauCeti.stdSymplecticForm.hamiltonianVectorField
          (normalizedChainHamiltonian (mljNormalForm lam n m) N) (γ τ)) τ) ↔
      (∀ t, HasDerivAt
        (fun t ↦ mljChainStep1Map mass ε₀ a n m N
          (mljChainStep2Map ε₀ a lam n m N
            (γ (t / Real.sqrt (mass / iteratedDeriv 2 (mljPotential ε₀ a n m) a)))))
        (TauCeti.stdSymplecticForm.hamiltonianVectorField
          (mljChainHamiltonian mass ε₀ a n m N)
          (mljChainStep1Map mass ε₀ a n m N
            (mljChainStep2Map ε₀ a lam n m N
              (γ (t / Real.sqrt (mass / iteratedDeriv 2 (mljPotential ε₀ a n m) a)))))) t) := by
  have hf := isGenericMinimumAt_mljPotential hε₀ ha hm hmn
  have hdiff : ∀ τ (i : Fin N), DifferentiableAt ℝ (mljPotential ε₀ a n m)
      (a + lam * iteratedDeriv 2 (mljPotential ε₀ a n m) a *
        (extendZeroEnds N (γ τ).1 i.succ - extendZeroEnds N (γ τ).1 i.castSucc) /
        iteratedDeriv 3 (mljPotential ε₀ a n m) a) := by
    intro τ i
    set ξ := extendZeroEnds N (γ τ).1 i.succ - extendZeroEnds N (γ τ).1 i.castSucc
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hs_ne : (n : ℝ) + m + 3 ≠ 0 := by positivity
    have harg : a + lam * iteratedDeriv 2 (mljPotential ε₀ a n m) a * ξ /
        iteratedDeriv 3 (mljPotential ε₀ a n m) a =
        a * (1 - lam * ξ / ((n : ℝ) + m + 3)) := by
      rw [iteratedDeriv_two_mljPotential ε₀ ha.ne' hmn.ne,
        iteratedDeriv_three_mljPotential ε₀ ha.ne' hmn.ne]
      field_simp [hε₀.ne', ha.ne', hm_ne, hn_ne, hs_ne]
      ring
    rw [harg]
    exact differentiableAt_mljPotential ε₀ n m ha (mul_pos ha (hpos τ i))
  have hiff := hasDerivAt_chainNormalization_lambdaNormalForm_iff N hf hmass ha.ne' hlam γ hdiff
  rw [lambdaNormalForm_mljPotential hε₀.ne' ha.ne' hmn.ne] at hiff
  rw [funext (mljChainHamiltonian_def mass ε₀ a n m N), mljChainStep1Map_def, mljChainStep2Map_def]
  exact hiff

/-- **Quantitative `O(1 / n)` MLJ-to-Toda Chain Approximation.** On any bounded subset `B` of
`ChainPhaseSpace N`, there exists `C > 0` such that eventually for large `n`, all physical bond
lengths along the two-step canonical image of `B` remain strictly positive and
`|H_{V_{nm}}(z) - H_Toda(z)| ≤ C / n` uniformly on `B`. -/
theorem exists_normalizedChainHamiltonian_mljNormalForm_sub_todaChain_le
    {lam : ℝ} (hlam : lam ≠ 0) {m : ℕ} (hm : 0 < m) (N : ℕ)
    {B : Set (ChainPhaseSpace N)} (hB : Bornology.IsBounded B) :
    ∃ C > 0, ∀ᶠ n : ℕ in Filter.atTop,
      (∀ z ∈ B, ∀ i : Fin N,
        0 < 1 - lam * (extendZeroEnds N z.1 i.succ - extendZeroEnds N z.1 i.castSucc) /
          ((n : ℝ) + m + 3)) ∧
      ∀ z ∈ B, |normalizedChainHamiltonian (mljNormalForm lam n m) N z -
        todaChainHamiltonian lam N z| ≤ C / (n : ℝ) := by
  let I : Set ℝ := {ξ : ℝ | ∃ z ∈ B, ∃ i : Fin N,
    ξ = extendZeroEnds N z.1 i.succ - extendZeroEnds N z.1 i.castSucc}
  obtain ⟨C₀, _, hev⟩ := exists_mljNormalForm_sub_todaPotential_le hm hlam
    (isBounded_bondStrains_of_isBounded hB)
  refine ⟨max ((N : ℝ) * C₀) 1, by positivity, ?_⟩
  filter_upwards [hev, Filter.eventually_gt_atTop 0] with n hn hn0
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  refine ⟨fun z hz i ↦ hn.1 _ ⟨z, hz, i, rfl⟩, fun z hz ↦ ?_⟩
  rw [todaChainHamiltonian_def]
  exact (abs_normalizedChainHamiltonian_sub_le (I := I) (fun ξ hξ ↦ hn.2 ξ hξ)
    (fun i ↦ ⟨z, hz, i, rfl⟩)).trans
    ((by ring : (N : ℝ) * (C₀ / (n : ℝ)) = ((N : ℝ) * C₀) / (n : ℝ)).trans_le
      (div_le_div_of_nonneg_right (le_max_left _ _) hn_pos.le))

/-- Eventually in `n`, the phase-space deviation `|H_{V_{nm}}(z) - H_Toda(z)|` is bounded above on
any bounded `B : Set (ChainPhaseSpace N)`. -/
theorem bddAbove_abs_normalizedChainHamiltonian_mljNormalForm_sub_todaChain
    {lam : ℝ} (hlam : lam ≠ 0) {m : ℕ} (hm : 0 < m) (N : ℕ)
    {B : Set (ChainPhaseSpace N)} (hB : Bornology.IsBounded B) :
    ∀ᶠ n : ℕ in Filter.atTop,
      BddAbove ((fun z ↦ |normalizedChainHamiltonian (mljNormalForm lam n m) N z -
        todaChainHamiltonian lam N z|) '' B) := by
  obtain ⟨C, _, hev⟩ := exists_normalizedChainHamiltonian_mljNormalForm_sub_todaChain_le
    hlam hm N hB
  filter_upwards [hev] with n hn
  exact ⟨C / (n : ℝ), by rintro _ ⟨z, hz, rfl⟩; exact hn.2 z hz⟩

/-- **Supremum `O(1 / n)` MLJ-to-Toda Chain Convergence.** On any nonempty bounded subset `B` of
`ChainPhaseSpace N`, `sup_{z ∈ B} |H_{V_{nm}}(z) - H_Toda(z)| = O(1 / n)`. -/
theorem sSup_abs_normalizedChainHamiltonian_mljNormalForm_sub_todaChain_isBigO
    {lam : ℝ} (hlam : lam ≠ 0) {m : ℕ} (hm : 0 < m) (N : ℕ)
    {B : Set (ChainPhaseSpace N)} (hBne : B.Nonempty) (hB : Bornology.IsBounded B) :
    (fun n : ℕ ↦ sSup ((fun z ↦ |normalizedChainHamiltonian (mljNormalForm lam n m) N z -
      todaChainHamiltonian lam N z|) '' B)) =O[Filter.atTop] (fun n : ℕ ↦ (1 : ℝ) / n) := by
  obtain ⟨C, _, hev⟩ := exists_normalizedChainHamiltonian_mljNormalForm_sub_todaChain_le
    hlam hm N hB
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [hev, Filter.eventually_gt_atTop 0] with n hn hn0
  have hb : BddAbove ((fun z ↦ |normalizedChainHamiltonian (mljNormalForm lam n m) N z -
      todaChainHamiltonian lam N z|) '' B) :=
    ⟨C / (n : ℝ), by rintro _ ⟨z, hz, rfl⟩; exact hn.2 z hz⟩
  obtain ⟨z₀, hz₀⟩ := hBne
  have hsup_nonneg : 0 ≤ sSup ((fun z ↦ |normalizedChainHamiltonian (mljNormalForm lam n m) N z -
      todaChainHamiltonian lam N z|) '' B) :=
    (abs_nonneg _).trans (le_csSup hb (mem_image_of_mem _ hz₀))
  have hsup_le : sSup ((fun z ↦ |normalizedChainHamiltonian (mljNormalForm lam n m) N z -
      todaChainHamiltonian lam N z|) '' B) ≤ C / (n : ℝ) :=
    csSup_le ⟨_, mem_image_of_mem _ hz₀⟩ (by rintro _ ⟨z, hz, rfl⟩; exact hn.2 z hz)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hsup_nonneg,
    abs_of_pos (one_div_pos.mpr hn_pos), ← div_eq_mul_one_div]
  exact hsup_le

/-- Uniform convergence of the normalized MLJ chain Hamiltonians to `todaChainHamiltonian lam N` on
every bounded subset `B` of `ChainPhaseSpace N`. -/
theorem tendstoUniformlyOn_normalizedChainHamiltonian_mljNormalForm_todaChain
    {lam : ℝ} (hlam : lam ≠ 0) {m : ℕ} (hm : 0 < m) (N : ℕ)
    {B : Set (ChainPhaseSpace N)} (hB : Bornology.IsBounded B) :
    TendstoUniformlyOn (fun n : ℕ ↦ normalizedChainHamiltonian (mljNormalForm lam n m) N)
      (todaChainHamiltonian lam N) Filter.atTop B := by
  obtain ⟨C, _, hev⟩ := exists_normalizedChainHamiltonian_mljNormalForm_sub_todaChain_le
    hlam hm N hB
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have htend := tendsto_one_div_atTop_nhds_zero_nat.const_mul C
  rw [mul_zero] at htend
  filter_upwards [hev, htend.eventually (gt_mem_nhds hε)] with n hn hnε z hz
  have hlt : C / (n : ℝ) < ε := by rwa [div_eq_mul_one_div]
  rw [Real.dist_eq, abs_sub_comm]
  exact (hn.2 z hz).trans_lt hlt

/-- **Unified Canonical Toda Approximation Theorem.** For every fixed mass `mass > 0`, well depth
`\varepsilon_0 > 0`, lattice spacing `a > 0`, nonzero scale parameter `\lambda \ne 0`, attractive
exponent `m > 0`, chain length `N`, and nonempty bounded phase-space region
`B \subseteq ChainPhaseSpace N`:
1. for every `n > m`, the two-step affine transformation
   `mljChainStep1Map mass \varepsilon_0 a n m N ∘ mljChainStep2Map \varepsilon_0 a \lambda n m N`
   is canonical with explicit nonzero valence, pulls `mljChainHamiltonian` back to
   `normalizedChainHamiltonian (mljNormalForm \lambda n m) N` up to exact energy scaling and
   ground-state shift `-N \varepsilon_0`, and intertwines collision-free trajectories; and
2. as `n → ∞`, `sup_{z ∈ B} |H_{V_{nm}}(z) - H_Toda(z)| = O(1 / n)` while all physical bond lengths
   on `B` remain strictly positive for large `n`. -/
theorem mlj_chain_canonical_toda_approximation {mass ε₀ a lam : ℝ}
    (hmass : 0 < mass) (hε₀ : 0 < ε₀) (ha : 0 < a) (hlam : lam ≠ 0)
    {m : ℕ} (hm : 0 < m) (N : ℕ)
    {B : Set (ChainPhaseSpace N)} (hBne : B.Nonempty) (hB : Bornology.IsBounded B) :
    (∀ n, m < n →
      IsCanonicalWithValence TauCeti.stdSymplecticForm TauCeti.stdSymplecticForm
        ((lam / ((n : ℝ) + m + 3)) ^ 2 *
          (a ^ 2 * Real.sqrt (mass * iteratedDeriv 2 (mljPotential ε₀ a n m) a)))
        (mljChainStep1Map mass ε₀ a n m N ∘ mljChainStep2Map ε₀ a lam n m N) ∧
      (∀ z : ChainPhaseSpace N,
        mljChainHamiltonian mass ε₀ a n m N
            (mljChainStep1Map mass ε₀ a n m N (mljChainStep2Map ε₀ a lam n m N z)) =
          (ε₀ * (m : ℝ) * n * (lam / ((n : ℝ) + m + 3)) ^ 2) *
            normalizedChainHamiltonian (mljNormalForm lam n m) N z -
          (N : ℝ) * ε₀)) ∧
    (∀ᶠ n : ℕ in Filter.atTop,
      ∀ z ∈ B, ∀ i : Fin N,
        0 < 1 - lam * (extendZeroEnds N z.1 i.succ - extendZeroEnds N z.1 i.castSucc) /
          ((n : ℝ) + m + 3)) ∧
    ((fun n : ℕ ↦ sSup ((fun z ↦ |normalizedChainHamiltonian (mljNormalForm lam n m) N z -
      todaChainHamiltonian lam N z|) '' B)) =O[Filter.atTop] (fun n : ℕ ↦ (1 : ℝ) / n)) := by
  refine ⟨fun n hmn ↦
    ⟨isCanonicalWithValence_mljChainNormalization hε₀.ne' ha.ne' lam hm hmn N,
      mljChainHamiltonian_canonical_mljNormalForm hmass hε₀ ha hlam hm hmn N⟩,
    ?_,
    sSup_abs_normalizedChainHamiltonian_mljNormalForm_sub_todaChain_isBigO hlam hm N hBne hB⟩
  obtain ⟨_, _, hev⟩ := exists_normalizedChainHamiltonian_mljNormalForm_sub_todaChain_le
    hlam hm N hB
  filter_upwards [hev] with n hn
  exact hn.1

/-- **Concrete Intended-Domain Joint Non-Vacuity Witness.** On the classical `12`–`6`
Lennard–Jones potential (`n = 12, m = 6, \varepsilon_0 = 1, a = 1, \lambda = -2`) and a
non-degenerate three-bond fixed-ends chain (`N = 3`, two movable interior particles) on the unit
closed ball `B = Metric.closedBall 0 1`, all standing hypotheses of the main theorems hold
simultaneously: `mljPotential 1 1 12 6` has a generic minimum at `1`, its normalized form
`mljNormalForm (-2) 12 6` is in `(-2)`-normal form at `0` with `\Delta_4 = -10 / 63`, all physical
bond lengths on `B` remain strictly positive (`> 0`), and the two-step canonical map pulls
`mljChainHamiltonian` back to `normalizedChainHamiltonian (mljNormalForm (-2) 12 6) 3` with
strictly positive valence `4 * √72 / 441`. -/
theorem mlj_twelve_six_chain_intended_domain_witness :
    IsGenericMinimumAt (mljPotential 1 1 12 6) 1 ∧
      IsLambdaNormalForm (mljNormalForm (-2) 12 6) (-2) ∧
      potentialInvariantCoeff (mljPotential 1 1 12 6) 1 4 - 1 = -10 / 63 ∧
      (∀ z ∈ Metric.closedBall (0 : ChainPhaseSpace 3) 1, ∀ i : Fin 3,
        0 < 1 - (-2 : ℝ) * (extendZeroEnds 3 z.1 i.succ - extendZeroEnds 3 z.1 i.castSucc) /
          ((12 : ℝ) + 6 + 3)) ∧
      (∀ z : ChainPhaseSpace 3,
        mljChainHamiltonian 1 1 1 12 6 3
            (mljChainStep1Map 1 1 1 12 6 3 (mljChainStep2Map 1 1 (-2) 12 6 3 z)) =
          (32 / 49 : ℝ) * normalizedChainHamiltonian (mljNormalForm (-2) 12 6) 3 z - 3) := by
  refine ⟨isGenericMinimumAt_mljPotential one_pos one_pos (by decide) (by decide),
    isLambdaNormalForm_mljNormalForm (by norm_num) (by decide) (by decide),
    (potentialInvariantCoeff_mljPotential_twelve_six_four one_ne_zero one_ne_zero).1,
    ?_, fun z ↦ ?_⟩
  · intro z hz i
    have hz1 : ‖z.1‖ ≤ 1 := by
      have hdist : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      exact (le_max_left ‖z.1‖ ‖z.2‖).trans hdist
    have hcoord (j : Fin 4) : |extendZeroEnds 3 z.1 j| ≤ 1 := by
      rw [extendZeroEnds_def]
      split_ifs
      · norm_num
      · norm_num
      · exact (PiLp.norm_apply_le z.1 ⟨(j : ℕ) - 1, by omega⟩).trans hz1
    have hξ : |extendZeroEnds 3 z.1 i.succ - extendZeroEnds 3 z.1 i.castSucc| ≤ 2 := by
      have htri := abs_add_le (extendZeroEnds 3 z.1 i.succ) (-(extendZeroEnds 3 z.1 i.castSucc))
      rw [abs_neg, ← sub_eq_add_neg] at htri
      linarith [hcoord i.succ, hcoord i.castSucc]
    have hlo : -2 ≤ extendZeroEnds 3 z.1 i.succ - extendZeroEnds 3 z.1 i.castSucc :=
      (abs_le.mp hξ).1
    linarith
  · have h := mljChainHamiltonian_canonical_mljNormalForm (mass := 1) (ε₀ := 1) (a := 1)
      (lam := -2) (n := 12) (m := 6) one_pos one_pos one_pos (by norm_num)
      (by decide) (by decide) 3 z
    norm_num at h ⊢
    exact h


/-- **Quantitative `O(1 / n)` Generalized-Tail Chain Approximation.** -/
theorem exists_normalizedChainHamiltonian_generalizedMlj_sub_todaChain_le
    {ε₀ a lam : ℝ} {m N : ℕ} {φ : ℝ → ℝ} {B : Set (ChainPhaseSpace N)}
    (hε₀ : ε₀ ≠ 0) (ha : a ≠ 0) (hlam : lam ≠ 0) (hm : 0 < m)
    (hφ : AnalyticAt ℝ φ 1) (hφ1 : φ 1 = 1) (hφ' : deriv φ 1 = -(m : ℝ))
    (hB : Bornology.IsBounded B) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ z ∈ B,
      |normalizedChainHamiltonian
          (lambdaNormalForm lam (generalizedMljPotential ε₀ a n m φ) a) N z -
        todaChainHamiltonian lam N z| ≤ C / (n : ℝ) := by
  obtain ⟨C₀, _, N₀, hN₀⟩ :=
    exists_lambdaNormalForm_generalizedMljPotential_sub_todaPotential_le
      hε₀ ha hlam hm hφ hφ1 hφ' (isBounded_bondStrains_of_isBounded hB)
  refine ⟨max ((N : ℝ) * C₀) 1, by positivity, max N₀ 1, fun n hn z hz ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [todaChainHamiltonian_def]
  exact (abs_normalizedChainHamiltonian_sub_le
    (fun ξ hξ ↦ hN₀ n ((le_max_left _ _).trans hn) ξ hξ) (fun i ↦ ⟨z, hz, i, rfl⟩)).trans
    ((by ring : (N : ℝ) * (C₀ / (n : ℝ)) = ((N : ℝ) * C₀) / (n : ℝ)).trans_le
      (div_le_div_of_nonneg_right (le_max_left _ _) hn_pos.le))

/-- Boundedness of the chain Hamiltonian difference on a bounded `B : Set (ChainPhaseSpace N)`. -/
theorem bddAbove_abs_normalizedChainHamiltonian_generalizedMlj_sub_todaChain
    {ε₀ a lam : ℝ} {m N : ℕ} {φ : ℝ → ℝ} {B : Set (ChainPhaseSpace N)}
    (hε₀ : ε₀ ≠ 0) (ha : a ≠ 0) (hlam : lam ≠ 0) (hm : 0 < m)
    (hφ : AnalyticAt ℝ φ 1) (hφ1 : φ 1 = 1) (hφ' : deriv φ 1 = -(m : ℝ))
    (hB : Bornology.IsBounded B) :
    ∀ᶠ n : ℕ in Filter.atTop, BddAbove ((fun z ↦ |normalizedChainHamiltonian
      (lambdaNormalForm lam (generalizedMljPotential ε₀ a n m φ) a) N z -
      todaChainHamiltonian lam N z|) '' B) :=
  bddAbove_abs_image_of_inv_nat
    (exists_normalizedChainHamiltonian_generalizedMlj_sub_todaChain_le
      hε₀ ha hlam hm hφ hφ1 hφ' hB)

/-- **Asymptotic `O(1 / n)` Generalized-Tail Chain Supremum Error.** -/
theorem sSup_abs_normalizedChainHamiltonian_generalizedMlj_sub_todaChain_isBigO
    {ε₀ a lam : ℝ} {m N : ℕ} {φ : ℝ → ℝ} {B : Set (ChainPhaseSpace N)}
    (hε₀ : ε₀ ≠ 0) (ha : a ≠ 0) (hlam : lam ≠ 0) (hm : 0 < m)
    (hφ : AnalyticAt ℝ φ 1) (hφ1 : φ 1 = 1) (hφ' : deriv φ 1 = -(m : ℝ))
    (hBne : B.Nonempty) (hB : Bornology.IsBounded B) :
    (fun n : ℕ ↦ sSup ((fun z ↦ |normalizedChainHamiltonian
      (lambdaNormalForm lam (generalizedMljPotential ε₀ a n m φ) a) N z -
      todaChainHamiltonian lam N z|) '' B)) =O[Filter.atTop] (fun n : ℕ ↦ (1 : ℝ) / n) :=
  sSup_abs_image_isBigO_of_inv_nat hBne
    (exists_normalizedChainHamiltonian_generalizedMlj_sub_todaChain_le
      hε₀ ha hlam hm hφ hφ1 hφ' hB)

/-- **Uniform Convergence of Normalized Generalized-Tail Chains to the Toda Chain.** -/
theorem tendstoUniformlyOn_normalizedChainHamiltonian_generalizedMlj_todaChain
    {ε₀ a lam : ℝ} {m N : ℕ} {φ : ℝ → ℝ} {B : Set (ChainPhaseSpace N)}
    (hε₀ : ε₀ ≠ 0) (ha : a ≠ 0) (hlam : lam ≠ 0) (hm : 0 < m)
    (hφ : AnalyticAt ℝ φ 1) (hφ1 : φ 1 = 1) (hφ' : deriv φ 1 = -(m : ℝ))
    (hB : Bornology.IsBounded B) :
    TendstoUniformlyOn (fun n : ℕ ↦ normalizedChainHamiltonian
      (lambdaNormalForm lam (generalizedMljPotential ε₀ a n m φ) a) N)
      (todaChainHamiltonian lam N) Filter.atTop B :=
  tendstoUniformlyOn_of_inv_nat
    (exists_normalizedChainHamiltonian_generalizedMlj_sub_todaChain_le
      hε₀ ha hlam hm hφ hφ1 hφ' hB)


/-- **Unified Canonical Toda Approximation for Generalized Attractive Tails.** For every `mass > 0`,
`ε₀ > 0`, `a > 0`, `lam ≠ 0`, `m > 0`, real-analytic tail `φ` at `1` with `φ 1 = 1` and
`deriv φ 1 = -m`, chain length `N`, and nonempty bounded `B ⊆ ChainPhaseSpace N`, eventually in `n`
the generalized MLJ pair potential has a generic minimum at `a`, its two-step canonical
normalization pulls `fixedEndsChainHamiltonian` back to `normalizedChainHamiltonian` up to exact
energy scaling and ground-state offset `-N * ε₀`, and the normalized chain Hamiltonian approximates
`todaChainHamiltonian lam N` uniformly on `B` at rate `O(1 / n)`. -/
theorem generalizedMlj_chain_canonical_toda_approximation {mass ε₀ a lam : ℝ}
    (hmass : 0 < mass) (hε₀ : 0 < ε₀) (ha : 0 < a) (hlam : lam ≠ 0)
    {m : ℕ} (hm : 0 < m) (N : ℕ) {φ : ℝ → ℝ}
    (hφ : AnalyticAt ℝ φ 1) (hφ1 : φ 1 = 1) (hφ' : deriv φ 1 = -(m : ℝ))
    {B : Set (ChainPhaseSpace N)} (hBne : B.Nonempty) (hB : Bornology.IsBounded B) :
    (∀ᶠ n : ℕ in Filter.atTop,
      let f := generalizedMljPotential ε₀ a n m φ
      let f2 := iteratedDeriv 2 f a
      let w := lam * a⁻¹ * f2 / iteratedDeriv 3 f a
      IsGenericMinimumAt f a ∧
      IsCanonicalWithValence TauCeti.stdSymplecticForm TauCeti.stdSymplecticForm
        (w ^ 2 * (a ^ 2 * Real.sqrt (mass * f2)))
        (chainStep1Map mass a f2 N ∘ chainStep2Map w N) ∧
      ∀ z : ChainPhaseSpace N,
        fixedEndsChainHamiltonian mass a f N (chainStep1Map mass a f2 N (chainStep2Map w N z)) =
          a ^ 2 * f2 * w ^ 2 * normalizedChainHamiltonian (lambdaNormalForm lam f a) N z -
            (N : ℝ) * ε₀) ∧
    ((fun n : ℕ ↦ sSup ((fun z ↦ |normalizedChainHamiltonian
      (lambdaNormalForm lam (generalizedMljPotential ε₀ a n m φ) a) N z -
      todaChainHamiltonian lam N z|) '' B)) =O[Filter.atTop] (fun n : ℕ ↦ (1 : ℝ) / n)) := by
  refine ⟨?_, sSup_abs_normalizedChainHamiltonian_generalizedMlj_sub_todaChain_isBigO
    hε₀.ne' ha.ne' hlam hm hφ hφ1 hφ' hBne hB⟩
  filter_upwards [eventually_isGenericMinimumAt_generalizedMljPotential hε₀ ha hm hφ hφ',
    Filter.eventually_gt_atTop m] with n hf hmn
  refine ⟨hf, isCanonicalWithValence_chainStep1Map_comp_chainStep2Map _ _ _ _ N, fun z ↦ ?_⟩
  rw [fixedEndsChainHamiltonian_canonical_lambdaNormalForm N hf hmass ha.ne' hlam z,
    generalizedMljPotential_apply_eq ha.ne' hφ1 hmn.ne]
  ring

end MLJChainIntegration

end Papers.arxiv_2307_00596
