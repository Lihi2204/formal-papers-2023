module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Koymans, Jesse Thorner, "Bounds for
   moments of $$\ell $$-torsion in class groups", arXiv:2309.07204,
   https://arxiv.org/abs/2309.07204, DOI: https://doi.org/10.1007/s00208-024-02839-3. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Chebotarev.ApproximateArtin
public import Papers.arxiv_2309_07204.Basic

import Papers.arxiv_2309_07204.AverageSBound
import Papers.arxiv_2309_07204.TorsionPointwiseBound

/-!
# High-Torsion Level Sets and Frequency Bounds in Number Field Families

This module formalizes the high-torsion level sets, exponential shells, and Proposition 5.3
(`\label{pAHQ}`) of Peter Koymans and Jesse Thorner, *Bounds for moments of $\ell$-torsion in
class groups* (`TorsionV7.tex`, lines 565–600):

1. **High-torsion level sets and exponential dyadic shells**:
   - `Papers.arxiv_2309_07204.highTorsionSet S ℓ Q H` models
     $A_\ell(Q; H) = \{K \in \mathcal{S}(Q) : |\mathrm{Cl}_K[\ell]| \ge H\}$;
   - `Papers.arxiv_2309_07204.torsionShell S ℓ Q H` models
     $B_\ell(Q; H) = \{K \in \mathcal{S}(Q) : H \le |\mathrm{Cl}_K[\ell]| < e H\}$.
   We also commit the Erratum 2 counterexample `erratum_highTorsionSet_unwindowed_infinite`
   demonstrating that omitting the dyadic window `(Q)` from the definition of $A_\ell(Q; H)$
   produces an infinite set over $\mathscr{F}_{\mathbb{Q}}^2$.
2. **Upper bound on large $\ell$-torsion level sets (`\label{pAHQ}`, Proposition 5.3)**:
   `exists_ncard_highTorsionSet_le` combines the Lemke Oliver–Thorner–Zaman relative degree-one
   prime-counting bound (`NumberField.lemkeOliverThornerZaman_relDegOnePrimeCount`), the pointwise
   Minkowski cell bound (`exists_classGroupTorsionCard_le_of_mem_extFamily`), and the average bound
   on $|S_\ell(K, Z)|$ (`exists_finset_sum_ncard_relDegOnePowerGenSet_le`) to prove uniformly in
   $\mathcal{S} \subseteq \mathscr{F}_k$, $Q \ge 1$, $H \ge 1$ that
   $$|A_\ell(Q; H)| \ll_{d, k, \ell, \varepsilon} \min\!\left\{|\mathcal{S}(Q)|,\,
     \frac{Q^{R/2 + \varepsilon}}{H^R}\right\}, \qquad R = \ell(d - 1) + 1.$$

## Main declarations

- `Papers.arxiv_2309_07204.highTorsionSet`, `Papers.arxiv_2309_07204.torsionShell`,
  `Papers.arxiv_2309_07204.erratum_highTorsionSet_unwindowed_infinite`.
- `Papers.arxiv_2309_07204.exists_ncard_highTorsionSet_le`.

## Source correspondence

- `TorsionV7.tex`:
  - Section 5, lines 537–563 (Theorem 5.1 `\label{thm:LOTZ}`, Corollary 5.2 `\label{cor:LOTZ}`):
    formalized in `PaperLib.NumberTheory.Chebotarev.ApproximateArtin` via
    `NumberField.lemkeOliverThornerZaman_primeCount*` and
    `NumberField.lemkeOliverThornerZaman_relDegOnePrimeCount*`.
  - Section 5, lines 565–596 (`\label{pAHQ}`, Proposition 5.3):
    `highTorsionSet`, `erratum_highTorsionSet_unwindowed_infinite`,
    `exists_ncard_highTorsionSet_le`.
  - Section 5, line 599 (`B_\ell(Q; H)`): `torsionShell`.

## Formalization notes

In `TorsionV7.tex` lines 565 and 599, the paper writes
$A_\ell(Q; H) := \{K \in \mathcal{S} : |\mathrm{Cl}_K[\ell]| \ge H\}$ and
$B_\ell(Q; H) := \{K \in \mathcal{S} : H \le |\mathrm{Cl}_K[\ell]| < e H\}$, omitting the dyadic
window `(Q)` on $\mathcal{S}$. The theorem `erratum_highTorsionSet_unwindowed_infinite` proves that
the literal unwindowed set $\{K \in \mathscr{F}_{\mathbb{Q}}^2(\mathbb{C}) : 1 \le
|\mathrm{Cl}_K[2]|\}$ is infinite while $\mathscr{F}_{\mathbb{Q}}^2(1) = \emptyset$, refuting the
unwindowed bound $|A_\ell(Q; H)| \le |\mathcal{S}(Q)|$. Both `highTorsionSet` and `torsionShell`
intersect with `NumberField.dyadicDiscrWindow S Q` as intended throughout Section 5.
-/

public section

open NumberField
open scoped NumberField

namespace Papers.arxiv_2309_07204

/-! ### 1. High-Torsion Level Sets, Dyadic Shells, and Erratum 2 Counterexample -/

section LevelSets

/-- The high-torsion level set $\{K \in \mathcal{S}(Q) : H \le |\mathrm{Cl}_K[\ell]|\}$ inside
the dyadic discriminant window `NumberField.dyadicDiscrWindow S Q`. -/
def highTorsionSet {k Ω : Type*} [Field k] [NumberField k] [Field Ω] [Algebra k Ω]
    (S : Set {F : IntermediateField k Ω // FiniteDimensional k F})
    (ℓ : ℕ) (Q H : ℝ) : Set {F : IntermediateField k Ω // FiniteDimensional k F} :=
  {K ∈ NumberField.dyadicDiscrWindow S Q | H ≤ (classGroupTorsionCard K.1 ℓ : ℝ)}

/-- Defining equation for `highTorsionSet`. -/
theorem highTorsionSet_def {k Ω : Type*} [Field k] [NumberField k] [Field Ω] [Algebra k Ω]
    (S : Set {F : IntermediateField k Ω // FiniteDimensional k F})
    (ℓ : ℕ) (Q H : ℝ) :
    highTorsionSet S ℓ Q H =
      {K ∈ NumberField.dyadicDiscrWindow S Q | H ≤ (classGroupTorsionCard K.1 ℓ : ℝ)} := by
  rw [highTorsionSet]

/-- Membership criterion for `highTorsionSet`. -/
@[simp, grind =]
theorem mem_highTorsionSet_iff {k Ω : Type*} [Field k] [NumberField k] [Field Ω] [Algebra k Ω]
    {S : Set {F : IntermediateField k Ω // FiniteDimensional k F}}
    {ℓ : ℕ} {Q H : ℝ} {K : {F : IntermediateField k Ω // FiniteDimensional k F}} :
    K ∈ highTorsionSet S ℓ Q H ↔
      K ∈ NumberField.dyadicDiscrWindow S Q ∧ H ≤ (classGroupTorsionCard K.1 ℓ : ℝ) := by
  rw [highTorsionSet_def]; rfl

/-- `highTorsionSet S ℓ Q H` is a subset of `NumberField.dyadicDiscrWindow S Q`. -/
theorem highTorsionSet_subset_dyadicDiscrWindow {k Ω : Type*} [Field k] [NumberField k]
    [Field Ω] [Algebra k Ω]
    (S : Set {F : IntermediateField k Ω // FiniteDimensional k F})
    (ℓ : ℕ) (Q H : ℝ) :
    highTorsionSet S ℓ Q H ⊆ NumberField.dyadicDiscrWindow S Q :=
  fun _ hK ↦ (mem_highTorsionSet_iff.mp hK).1

/-- `highTorsionSet S ℓ Q H` is finite by Hermite's theorem for dyadic discriminant windows. -/
theorem finite_highTorsionSet {k Ω : Type*} [Field k] [NumberField k] [Field Ω] [Algebra k Ω]
    (S : Set {F : IntermediateField k Ω // FiniteDimensional k F})
    (ℓ : ℕ) (Q H : ℝ) :
    (highTorsionSet S ℓ Q H).Finite :=
  (NumberField.finite_dyadicDiscrWindow S Q).subset
    (highTorsionSet_subset_dyadicDiscrWindow S ℓ Q H)

/-- The cardinality of `highTorsionSet S ℓ Q H` is at most that of the dyadic window. -/
theorem ncard_highTorsionSet_le_ncard_dyadicDiscrWindow {k Ω : Type*} [Field k] [NumberField k]
    [Field Ω] [Algebra k Ω]
    (S : Set {F : IntermediateField k Ω // FiniteDimensional k F})
    (ℓ : ℕ) (Q H : ℝ) :
    (highTorsionSet S ℓ Q H).ncard ≤ (NumberField.dyadicDiscrWindow S Q).ncard :=
  Set.ncard_le_ncard (highTorsionSet_subset_dyadicDiscrWindow S ℓ Q H)
    (NumberField.finite_dyadicDiscrWindow S Q)

/-- Monotonicity of `highTorsionSet` in the family `S`. -/
theorem highTorsionSet_mono_left {k Ω : Type*} [Field k] [NumberField k] [Field Ω] [Algebra k Ω]
    {S T : Set {F : IntermediateField k Ω // FiniteDimensional k F}} (hST : S ⊆ T)
    (ℓ : ℕ) (Q H : ℝ) :
    highTorsionSet S ℓ Q H ⊆ highTorsionSet T ℓ Q H := fun _ hK ↦ by
  obtain ⟨hw, hH⟩ := mem_highTorsionSet_iff.mp hK
  exact mem_highTorsionSet_iff.mpr ⟨NumberField.dyadicDiscrWindow_mono hST Q hw, hH⟩

/-- Antitonicity of `highTorsionSet` in the lower cutoff `H`. -/
theorem highTorsionSet_anti_right {k Ω : Type*} [Field k] [NumberField k] [Field Ω] [Algebra k Ω]
    (S : Set {F : IntermediateField k Ω // FiniteDimensional k F})
    (ℓ : ℕ) (Q : ℝ) {H₁ H₂ : ℝ} (hH : H₁ ≤ H₂) :
    highTorsionSet S ℓ Q H₂ ⊆ highTorsionSet S ℓ Q H₁ := fun _ hK ↦ by
  obtain ⟨hw, h2⟩ := mem_highTorsionSet_iff.mp hK
  exact mem_highTorsionSet_iff.mpr ⟨hw, hH.trans h2⟩

/-- The exponential dyadic torsion shell
$\{K \in \mathcal{S}(Q) : H \le |\mathrm{Cl}_K[\ell]| < e H\}$ inside the dyadic discriminant
window `NumberField.dyadicDiscrWindow S Q`. -/
def torsionShell {k Ω : Type*} [Field k] [NumberField k] [Field Ω] [Algebra k Ω]
    (S : Set {F : IntermediateField k Ω // FiniteDimensional k F})
    (ℓ : ℕ) (Q H : ℝ) : Set {F : IntermediateField k Ω // FiniteDimensional k F} :=
  {K ∈ NumberField.dyadicDiscrWindow S Q |
    H ≤ (classGroupTorsionCard K.1 ℓ : ℝ) ∧
      (classGroupTorsionCard K.1 ℓ : ℝ) < Real.exp 1 * H}

/-- Defining equation for `torsionShell`. -/
theorem torsionShell_def {k Ω : Type*} [Field k] [NumberField k] [Field Ω] [Algebra k Ω]
    (S : Set {F : IntermediateField k Ω // FiniteDimensional k F})
    (ℓ : ℕ) (Q H : ℝ) :
    torsionShell S ℓ Q H =
      {K ∈ NumberField.dyadicDiscrWindow S Q |
        H ≤ (classGroupTorsionCard K.1 ℓ : ℝ) ∧
          (classGroupTorsionCard K.1 ℓ : ℝ) < Real.exp 1 * H} := by
  rw [torsionShell]

/-- Membership criterion for `torsionShell`. -/
@[simp, grind =]
theorem mem_torsionShell_iff {k Ω : Type*} [Field k] [NumberField k] [Field Ω] [Algebra k Ω]
    {S : Set {F : IntermediateField k Ω // FiniteDimensional k F}}
    {ℓ : ℕ} {Q H : ℝ} {K : {F : IntermediateField k Ω // FiniteDimensional k F}} :
    K ∈ torsionShell S ℓ Q H ↔
      K ∈ NumberField.dyadicDiscrWindow S Q ∧
        H ≤ (classGroupTorsionCard K.1 ℓ : ℝ) ∧
        (classGroupTorsionCard K.1 ℓ : ℝ) < Real.exp 1 * H := by
  rw [torsionShell_def]; rfl

/-- Every element of `torsionShell S ℓ Q H` belongs to `highTorsionSet S ℓ Q H`. -/
theorem torsionShell_subset_highTorsionSet {k Ω : Type*} [Field k] [NumberField k]
    [Field Ω] [Algebra k Ω]
    (S : Set {F : IntermediateField k Ω // FiniteDimensional k F})
    (ℓ : ℕ) (Q H : ℝ) :
    torsionShell S ℓ Q H ⊆ highTorsionSet S ℓ Q H := fun _ hK ↦ by
  obtain ⟨hw, hH, _⟩ := mem_torsionShell_iff.mp hK
  exact mem_highTorsionSet_iff.mpr ⟨hw, hH⟩

/-- `torsionShell S ℓ Q H` is a subset of `NumberField.dyadicDiscrWindow S Q`. -/
theorem torsionShell_subset_dyadicDiscrWindow {k Ω : Type*} [Field k] [NumberField k]
    [Field Ω] [Algebra k Ω]
    (S : Set {F : IntermediateField k Ω // FiniteDimensional k F})
    (ℓ : ℕ) (Q H : ℝ) :
    torsionShell S ℓ Q H ⊆ NumberField.dyadicDiscrWindow S Q :=
  (torsionShell_subset_highTorsionSet S ℓ Q H).trans
    (highTorsionSet_subset_dyadicDiscrWindow S ℓ Q H)

/-- `torsionShell S ℓ Q H` is finite. -/
theorem finite_torsionShell {k Ω : Type*} [Field k] [NumberField k] [Field Ω] [Algebra k Ω]
    (S : Set {F : IntermediateField k Ω // FiniteDimensional k F})
    (ℓ : ℕ) (Q H : ℝ) :
    (torsionShell S ℓ Q H).Finite :=
  (finite_highTorsionSet S ℓ Q H).subset (torsionShell_subset_highTorsionSet S ℓ Q H)

/-- The cardinality of `torsionShell S ℓ Q H` is at most that of `highTorsionSet S ℓ Q H`. -/
theorem ncard_torsionShell_le_ncard_highTorsionSet {k Ω : Type*} [Field k] [NumberField k]
    [Field Ω] [Algebra k Ω]
    (S : Set {F : IntermediateField k Ω // FiniteDimensional k F})
    (ℓ : ℕ) (Q H : ℝ) :
    (torsionShell S ℓ Q H).ncard ≤ (highTorsionSet S ℓ Q H).ncard :=
  Set.ncard_le_ncard (torsionShell_subset_highTorsionSet S ℓ Q H)
    (finite_highTorsionSet S ℓ Q H)

/-- Counterexample demonstrating that intersecting with `NumberField.dyadicDiscrWindow` is
necessary: the unwindowed set of quadratic subfields of `ℂ` with `1 ≤ |Cl_K[2]|` is infinite,
whereas the dyadic discriminant window at `Q = 1` is empty. -/
theorem erratum_highTorsionSet_unwindowed_infinite :
    {K ∈ NumberField.extFamily ℚ ℂ 2 | (1 : ℝ) ≤ (classGroupTorsionCard K.1 2 : ℝ)}.Infinite ∧
      NumberField.dyadicDiscrWindow (NumberField.extFamily ℚ ℂ 2) 1 = ∅ := by
  constructor
  · have heq :
        {K ∈ NumberField.extFamily ℚ ℂ 2 | (1 : ℝ) ≤ (classGroupTorsionCard K.1 2 : ℝ)} =
          NumberField.extFamily ℚ ℂ 2 := by
      ext K
      simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro _
      exact_mod_cast one_le_classGroupTorsionCard K.1 2
    rw [heq]
    intro hfin
    let Q : ℝ := max 32 (32 * (((NumberField.extFamily ℚ ℂ 2).ncard : ℝ) + 1))
    have hQ32 : 32 ≤ Q := le_max_left _ _
    have hlo : (1 / 32 : ℝ) * Q ≤
        ((NumberField.dyadicDiscrWindow (NumberField.extFamily ℚ ℂ 2) Q).ncard : ℝ) :=
      NumberField.le_ncard_dyadicDiscrWindow_extFamily_rat_two ℂ hQ32
    have hhi : ((NumberField.dyadicDiscrWindow (NumberField.extFamily ℚ ℂ 2) Q).ncard : ℝ) ≤
        ((NumberField.extFamily ℚ ℂ 2).ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard
        (NumberField.dyadicDiscrWindow_subset (NumberField.extFamily ℚ ℂ 2) Q) hfin
    have hQbig : 32 * (((NumberField.extFamily ℚ ℂ 2).ncard : ℝ) + 1) ≤ Q := le_max_right _ _
    linarith
  · ext K
    simp only [NumberField.mem_dyadicDiscrWindow_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hK_ext _ hle
    have h3 : (3 : ℝ) ≤ |(NumberField.discr K.1 : ℝ)| :=
      NumberField.three_le_abs_discr_of_mem_extFamily (by omega : 2 ≤ 2) hK_ext
    linarith

end LevelSets

/-! ### 2. Auxiliary Analytic Inequalities -/

section AnalyticHelpers

/-- For any real exponent `M ≥ 0` and any `η > 0`, there exists `C > 0` such that
`(Real.log x) ^ M ≤ C * x ^ η` for all `x ≥ 1`. -/
private lemma exists_log_rpow_le_mul_rpow {M η : ℝ} (hM : 0 ≤ M) (hη : 0 < η) :
    ∃ C > (0 : ℝ), ∀ {x : ℝ}, 1 ≤ x → (Real.log x) ^ M ≤ C * x ^ η := by
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · refine ⟨1, one_pos, fun {x} hx ↦ ?_⟩
    rw [Real.rpow_zero, one_mul]
    exact Real.one_le_rpow hx hη.le
  · let δ : ℝ := η / M
    have hδ : 0 < δ := div_pos hη hM_pos
    refine ⟨(δ⁻¹) ^ M, Real.rpow_pos_of_pos (inv_pos.mpr hδ) M, fun {x} hx ↦ ?_⟩
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
    have hexp : δ * Real.log x ≤ x ^ δ := by
      rw [Real.rpow_def_of_pos hx_pos, mul_comm (Real.log x) δ]
      linarith [Real.add_one_le_exp (δ * Real.log x)]
    have hbase : Real.log x ≤ δ⁻¹ * x ^ δ := by
      have h1 : Real.log x = δ⁻¹ * (δ * Real.log x) := by field_simp [hδ.ne']
      rw [h1]
      exact mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr hδ.le)
    calc (Real.log x) ^ M
        ≤ (δ⁻¹ * x ^ δ) ^ M := Real.rpow_le_rpow hlog_nn hbase hM
      _ = (δ⁻¹) ^ M * (x ^ δ) ^ M :=
          Real.mul_rpow (inv_nonneg.mpr hδ.le) (Real.rpow_nonneg hx_pos.le δ)
      _ = (δ⁻¹) ^ M * x ^ η := by
          rw [← Real.rpow_mul hx_pos.le, div_mul_cancel₀ η hM_pos.ne']

/-- For any `c > 0`, `η > 0`, and `M ≥ 0`, there exists `Q₀ ≥ 2` such that
`(Real.log (2 * Q)) ^ M ≤ c * Q ^ η` for all `Q ≥ Q₀`. -/
private lemma exists_rpow_ge_log_rpow_threshold {c η M : ℝ}
    (hc : 0 < c) (hη : 0 < η) (hM : 0 ≤ M) :
    ∃ Q₀ : ℝ, 2 ≤ Q₀ ∧ ∀ {Q : ℝ}, Q₀ ≤ Q → (Real.log (2 * Q)) ^ M ≤ c * Q ^ η := by
  obtain ⟨C₁, hC₁, hlog⟩ := exists_log_rpow_le_mul_rpow hM (half_pos hη)
  let K : ℝ := C₁ * (2 : ℝ) ^ (η / 2) / c
  have hK : 0 < K := by positivity
  let Q₀ : ℝ := max 2 (K ^ (2 / η))
  refine ⟨Q₀, le_max_left _ _, fun {Q} hQ ↦ ?_⟩
  have hQ2 : 2 ≤ Q := (le_max_left _ _).trans hQ
  have hQ_pos : 0 < Q := by linarith
  have hQ_K : K ^ (2 / η) ≤ Q := (le_max_right _ _).trans hQ
  have hK_le : K ≤ Q ^ (η / 2) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hK.le _) hQ_K (half_pos hη).le
    rw [← Real.rpow_mul hK.le] at h
    have hmul : (2 / η) * (η / 2) = 1 := by field_simp [hη.ne']
    rwa [hmul, Real.rpow_one] at h
  have hC1_le : C₁ * (2 : ℝ) ^ (η / 2) ≤ c * Q ^ (η / 2) := by
    have h := mul_le_mul_of_nonneg_left hK_le hc.le
    have heq : c * K = C₁ * (2 : ℝ) ^ (η / 2) := by
      dsimp only [K]; field_simp [hc.ne']
    rwa [heq] at h
  calc (Real.log (2 * Q)) ^ M
      ≤ C₁ * (2 * Q) ^ (η / 2) := hlog (by linarith)
    _ = (C₁ * (2 : ℝ) ^ (η / 2)) * Q ^ (η / 2) := by
        rw [Real.mul_rpow (by positivity) hQ_pos.le]; ring
    _ ≤ (c * Q ^ (η / 2)) * Q ^ (η / 2) :=
        mul_le_mul_of_nonneg_right hC1_le (Real.rpow_nonneg hQ_pos.le _)
    _ = c * (Q ^ (η / 2) * Q ^ (η / 2)) := by ring
    _ = c * Q ^ η := by rw [← Real.rpow_add hQ_pos, add_halves]

end AnalyticHelpers

/-! ### 3. Upper Bound on High-Torsion Level Sets -/

section HighTorsionBound

universe u v

/-- Exceptional-set contribution to `highTorsionSet`: when `A_fin ⊆ highTorsionSet S ℓ Q H` is
nonempty and every `K ∈ A_fin` satisfies `|Cl_K[ℓ]| ≤ C'_Lan * Q^(1/2 + δ₁)`, summing over
`A_fin ∩ E` contributes at most `C_LOTZ * C'_Lan^R * Q^(R/2 + ε) / H^R`. -/
private lemma sum_classGroupTorsionCard_inter_exceptional_le
    {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    {ℓ R : ℕ} (hR : 1 ≤ R) {Q H δ₁ ε C_LOTZ C'_Lan : ℝ}
    (hQ : 1 ≤ Q) (hH : 0 < H) (hC_LOTZ : 0 < C_LOTZ) (hC'_Lan : 0 < C'_Lan)
    (hH_le : H ≤ C'_Lan * Q ^ ((1 : ℝ) / 2 + δ₁))
    (hexp : ((R : ℝ) + 1) * δ₁ ≤ ε)
    (A_fin : Finset {F : IntermediateField k Ω // FiniteDimensional k F})
    (E : Set {F : IntermediateField k Ω // FiniteDimensional k F})
    (hE_fin : E.Finite) (hE_card : (E.ncard : ℝ) ≤ C_LOTZ * Q ^ δ₁)
    [DecidablePred (· ∈ hE_fin.toFinset)]
    (hLan : ∀ K ∈ A_fin, (classGroupTorsionCard K.1 ℓ : ℝ) ≤ C'_Lan * Q ^ ((1 : ℝ) / 2 + δ₁)) :
    (1 / H) * (∑ K ∈ A_fin.filter (· ∈ hE_fin.toFinset), (classGroupTorsionCard K.1 ℓ : ℝ)) ≤
      C_LOTZ * C'_Lan ^ R * (Q ^ ((R : ℝ) / 2 + ε) / H ^ R) := by
  have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  have hcard_le : ((A_fin.filter (· ∈ hE_fin.toFinset)).card : ℝ) ≤ C_LOTZ * Q ^ δ₁ := by
    have hsub : A_fin.filter (· ∈ hE_fin.toFinset) ⊆ hE_fin.toFinset :=
      fun _ hK ↦ (Finset.mem_filter.mp hK).2
    have hnat : (A_fin.filter (· ∈ hE_fin.toFinset)).card ≤ E.ncard := by
      rw [Set.ncard_eq_toFinset_card E hE_fin]
      exact Finset.card_le_card hsub
    exact (Nat.cast_le.mpr hnat).trans hE_card
  have hsum_le :
      (∑ K ∈ A_fin.filter (· ∈ hE_fin.toFinset), (classGroupTorsionCard K.1 ℓ : ℝ)) ≤
        C_LOTZ * C'_Lan * Q ^ ((1 : ℝ) / 2 + 2 * δ₁) := by
    calc (∑ K ∈ A_fin.filter (· ∈ hE_fin.toFinset), (classGroupTorsionCard K.1 ℓ : ℝ))
        ≤ ∑ _K ∈ A_fin.filter (· ∈ hE_fin.toFinset), (C'_Lan * Q ^ ((1 : ℝ) / 2 + δ₁)) :=
          Finset.sum_le_sum fun K hK ↦ hLan K (Finset.mem_filter.mp hK).1
      _ = ((A_fin.filter (· ∈ hE_fin.toFinset)).card : ℝ) *
            (C'_Lan * Q ^ ((1 : ℝ) / 2 + δ₁)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C_LOTZ * Q ^ δ₁) * (C'_Lan * Q ^ ((1 : ℝ) / 2 + δ₁)) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = C_LOTZ * C'_Lan * (Q ^ δ₁ * Q ^ ((1 : ℝ) / 2 + δ₁)) := by ring
      _ = C_LOTZ * C'_Lan * Q ^ ((1 : ℝ) / 2 + 2 * δ₁) := by
          rw [← Real.rpow_add hQ_pos]; congr 2; ring
  have h1_le : (1 : ℝ) ≤ (C'_Lan * Q ^ ((1 : ℝ) / 2 + δ₁) / H) ^ (R - 1) := by
    refine one_le_pow₀ ?_
    exact (one_le_div hH).mpr hH_le
  have hR_cast : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by
    rw [Nat.cast_sub hR, Nat.cast_one]
  have hpow_Q : (Q ^ ((1 : ℝ) / 2 + δ₁)) ^ (R - 1) =
      Q ^ (((R : ℝ) - 1) * ((1 : ℝ) / 2 + δ₁)) := by
    rw [← Real.rpow_natCast _ (R - 1), ← Real.rpow_mul hQ_pos.le, hR_cast, mul_comm]
  have hpow_H : H * H ^ (R - 1) = H ^ R := by
    rw [← pow_succ', Nat.sub_add_cancel hR]
  have hpow_C : C'_Lan * C'_Lan ^ (R - 1) = C'_Lan ^ R := by
    rw [← pow_succ', Nat.sub_add_cancel hR]
  have hQ_mono : Q ^ ((R : ℝ) / 2 + ((R : ℝ) + 1) * δ₁) ≤ Q ^ ((R : ℝ) / 2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hQ (by linarith)
  calc (1 / H) * (∑ K ∈ A_fin.filter (· ∈ hE_fin.toFinset), (classGroupTorsionCard K.1 ℓ : ℝ))
      ≤ (1 / H) * (C_LOTZ * C'_Lan * Q ^ ((1 : ℝ) / 2 + 2 * δ₁)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (C_LOTZ * C'_Lan * Q ^ ((1 : ℝ) / 2 + 2 * δ₁) / H) * 1 := by ring
    _ ≤ (C_LOTZ * C'_Lan * Q ^ ((1 : ℝ) / 2 + 2 * δ₁) / H) *
          (C'_Lan * Q ^ ((1 : ℝ) / 2 + δ₁) / H) ^ (R - 1) :=
        mul_le_mul_of_nonneg_left h1_le (by positivity)
    _ = C_LOTZ * (C'_Lan * C'_Lan ^ (R - 1)) *
          (Q ^ ((1 : ℝ) / 2 + 2 * δ₁) * (Q ^ ((1 : ℝ) / 2 + δ₁)) ^ (R - 1)) /
          (H * H ^ (R - 1)) := by
        rw [div_pow, mul_pow]; ring
    _ = C_LOTZ * C'_Lan ^ R *
          Q ^ ((R : ℝ) / 2 + ((R : ℝ) + 1) * δ₁) / H ^ R := by
        rw [hpow_C, hpow_H, hpow_Q, ← Real.rpow_add hQ_pos]
        congr 3; ring
    _ ≤ C_LOTZ * C'_Lan ^ R * Q ^ ((R : ℝ) / 2 + ε) / H ^ R := by
        gcongr
    _ = C_LOTZ * C'_Lan ^ R * (Q ^ ((R : ℝ) / 2 + ε) / H ^ R) := by ring

/-- Non-exceptional contribution to `highTorsionSet`: combining the pointwise bound on
`classGroupTorsionCard`, the Chebyshev lower bound on `relDegOnePrimeCount`, and the average bound
on `relDegOnePowerGenSet` at `Z = Q^(1/2 + 4 δ₁) / H`. -/
private lemma sum_classGroupTorsionCard_good_le
    {k Ω : Type*} [Field k] [NumberField k] [Field Ω] [Algebra k Ω]
    {d ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {Q H δ₁ ε c₁ c_tFW C_tFW C_avg C_log2 : ℝ}
    (hQ : 1 ≤ Q) (hH : 1 ≤ H) (hδ₁ : 0 < δ₁)
    (hc₁ : 0 < c₁) (hc_tFW : 0 < c_tFW) (hC_tFW : 0 < C_tFW) (hC_avg : 0 < C_avg)
    (hC_log2 : 0 < C_log2)
    (h4R : 4 * ((ℓ * (d - 1) + 1 : ℕ) : ℝ) * δ₁ ≤ ε)
    (hlog2 : (Real.log Q) ^ 2 ≤ C_log2 * Q ^ (2 * δ₁))
    (hsmall : (C_tFW * (2 : ℝ) ^ ((1 : ℝ) / 2 + δ₁) / c₁) *
      (Real.log Q / Q ^ (3 * δ₁)) ≤ 1 / 2)
    (A_good : Finset {F : IntermediateField k Ω // FiniteDimensional k F})
    (hA_discr : ∀ K ∈ A_good, |(NumberField.discr K.1 : ℝ)| ≤ 2 * Q)
    (hZ2 : 2 ≤ Q ^ ((1 : ℝ) / 2 + 4 * δ₁) / H)
    (hZQ : Q ^ ((1 : ℝ) / 2 + 4 * δ₁) / H ≤ Q)
    (hπ : ∀ K ∈ A_good,
      c₁ * (Q ^ ((1 : ℝ) / 2 + 4 * δ₁) / H) / Real.log (Q ^ ((1 : ℝ) / 2 + 4 * δ₁) / H) ≤
        NumberField.relDegOnePrimeCount k K.1 (Q ^ ((1 : ℝ) / 2 + 4 * δ₁) / H))
    (htFW : ∀ K ∈ A_good,
      (classGroupTorsionCard K.1 ℓ : ℝ) ≤
        C_tFW * (|(NumberField.discr K.1 : ℝ)| ^ ((1 : ℝ) / 2 + δ₁) /
              NumberField.relDegOnePrimeCount k K.1 (Q ^ ((1 : ℝ) / 2 + 4 * δ₁) / H) +
            |(NumberField.discr K.1 : ℝ)| ^ ((1 : ℝ) / 2 + δ₁) *
              ((relDegOnePowerGenSet k K.1 ℓ
                (c_tFW * (Q ^ ((1 : ℝ) / 2 + 4 * δ₁) / H) ^ ℓ)).ncard : ℝ) /
              (NumberField.relDegOnePrimeCount k K.1 (Q ^ ((1 : ℝ) / 2 + 4 * δ₁) / H)) ^ 2))
    (havg : (∑ K ∈ A_good,
      ((relDegOnePowerGenSet k K.1 ℓ
        (c_tFW * (Q ^ ((1 : ℝ) / 2 + 4 * δ₁) / H) ^ ℓ)).ncard : ℝ)) ≤
      C_avg * (c_tFW * (Q ^ ((1 : ℝ) / 2 + 4 * δ₁) / H) ^ ℓ) ^
        (((d - 1 : ℕ) : ℝ) + 2 / (ℓ : ℝ) + δ₁ / (ℓ : ℝ))) :
    let R : ℕ := ℓ * (d - 1) + 1
    let α_avg : ℝ := ((d - 1 : ℕ) : ℝ) + 2 / (ℓ : ℝ) + δ₁ / (ℓ : ℝ)
    let C_good : ℝ :=
      (C_tFW * (2 : ℝ) ^ ((1 : ℝ) / 2 + δ₁) / c₁ ^ 2) * C_avg * c_tFW ^ α_avg * C_log2
    (1 / H) * (∑ K ∈ A_good, (classGroupTorsionCard K.1 ℓ : ℝ)) ≤
      (1 / 2) * (A_good.card : ℝ) + C_good * (Q ^ ((R : ℝ) / 2 + ε) / H ^ R) := by
  intro R α_avg C_good
  set Z : ℝ := Q ^ ((1 : ℝ) / 2 + 4 * δ₁) / H
  have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  have hH_pos : 0 < H := lt_of_lt_of_le zero_lt_one hH
  have hZ_pos : 0 < Z := by linarith
  have hlogZ_pos : 0 < Real.log Z := Real.log_pos (by linarith)
  have hlogZ_le : Real.log Z ≤ Real.log Q := Real.log_le_log hZ_pos hZQ
  have hlow_pos : 0 < c₁ * Z / Real.log Z := by positivity
  have hterm : ∀ K ∈ A_good,
      (classGroupTorsionCard K.1 ℓ : ℝ) ≤
        (C_tFW * (2 : ℝ) ^ ((1 : ℝ) / 2 + δ₁) / c₁) *
          (Q ^ ((1 : ℝ) / 2 + δ₁) * Real.log Z / Z) +
        (C_tFW * (2 : ℝ) ^ ((1 : ℝ) / 2 + δ₁) / c₁ ^ 2) *
          (Q ^ ((1 : ℝ) / 2 + δ₁) * (Real.log Z) ^ 2 / Z ^ 2) *
            ((relDegOnePowerGenSet k K.1 ℓ (c_tFW * Z ^ ℓ)).ncard : ℝ) := fun K hK ↦ by
    have hπK : c₁ * Z / Real.log Z ≤ NumberField.relDegOnePrimeCount k K.1 Z := hπ K hK
    have hπK_pos : 0 < NumberField.relDegOnePrimeCount k K.1 Z := lt_of_lt_of_le hlow_pos hπK
    have hD_le : |(NumberField.discr K.1 : ℝ)| ^ ((1 : ℝ) / 2 + δ₁) ≤
        (2 : ℝ) ^ ((1 : ℝ) / 2 + δ₁) * Q ^ ((1 : ℝ) / 2 + δ₁) := by
      rw [← Real.mul_rpow (by positivity) hQ_pos.le]
      exact Real.rpow_le_rpow (abs_nonneg _) (hA_discr K hK) (by positivity)
    have hinv1 : 1 / NumberField.relDegOnePrimeCount k K.1 Z ≤ Real.log Z / (c₁ * Z) := by
      rw [one_div_le hπK_pos (by positivity)]
      simpa [div_eq_mul_inv, inv_div] using hπK
    have hinv2 : 1 / (NumberField.relDegOnePrimeCount k K.1 Z) ^ 2 ≤
        (Real.log Z) ^ 2 / (c₁ * Z) ^ 2 := by
      have hsq : (1 / NumberField.relDegOnePrimeCount k K.1 Z) ^ 2 ≤
          (Real.log Z / (c₁ * Z)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hinv1 2
      simpa [div_pow, one_pow] using hsq
    have h1 : |(NumberField.discr K.1 : ℝ)| ^ ((1 : ℝ) / 2 + δ₁) /
        NumberField.relDegOnePrimeCount k K.1 Z ≤
        (2 : ℝ) ^ ((1 : ℝ) / 2 + δ₁) * Q ^ ((1 : ℝ) / 2 + δ₁) * (Real.log Z / (c₁ * Z)) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul hD_le hinv1 (by positivity) (by positivity)
    have h2 : |(NumberField.discr K.1 : ℝ)| ^ ((1 : ℝ) / 2 + δ₁) *
        ((relDegOnePowerGenSet k K.1 ℓ (c_tFW * Z ^ ℓ)).ncard : ℝ) /
        (NumberField.relDegOnePrimeCount k K.1 Z) ^ 2 ≤
        (2 : ℝ) ^ ((1 : ℝ) / 2 + δ₁) * Q ^ ((1 : ℝ) / 2 + δ₁) *
          ((relDegOnePowerGenSet k K.1 ℓ (c_tFW * Z ^ ℓ)).ncard : ℝ) *
          ((Real.log Z) ^ 2 / (c₁ * Z) ^ 2) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hD_le (Nat.cast_nonneg _)) hinv2
        (by positivity) (by positivity)
    calc (classGroupTorsionCard K.1 ℓ : ℝ)
        ≤ C_tFW * (|(NumberField.discr K.1 : ℝ)| ^ ((1 : ℝ) / 2 + δ₁) /
              NumberField.relDegOnePrimeCount k K.1 Z +
            |(NumberField.discr K.1 : ℝ)| ^ ((1 : ℝ) / 2 + δ₁) *
              ((relDegOnePowerGenSet k K.1 ℓ (c_tFW * Z ^ ℓ)).ncard : ℝ) /
              (NumberField.relDegOnePrimeCount k K.1 Z) ^ 2) := htFW K hK
      _ ≤ C_tFW * ((2 : ℝ) ^ ((1 : ℝ) / 2 + δ₁) * Q ^ ((1 : ℝ) / 2 + δ₁) *
              (Real.log Z / (c₁ * Z)) +
            (2 : ℝ) ^ ((1 : ℝ) / 2 + δ₁) * Q ^ ((1 : ℝ) / 2 + δ₁) *
              ((relDegOnePowerGenSet k K.1 ℓ (c_tFW * Z ^ ℓ)).ncard : ℝ) *
              ((Real.log Z) ^ 2 / (c₁ * Z) ^ 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC_tFW.le
      _ = (C_tFW * (2 : ℝ) ^ ((1 : ℝ) / 2 + δ₁) / c₁) *
            (Q ^ ((1 : ℝ) / 2 + δ₁) * Real.log Z / Z) +
          (C_tFW * (2 : ℝ) ^ ((1 : ℝ) / 2 + δ₁) / c₁ ^ 2) *
            (Q ^ ((1 : ℝ) / 2 + δ₁) * (Real.log Z) ^ 2 / Z ^ 2) *
              ((relDegOnePowerGenSet k K.1 ℓ (c_tFW * Z ^ ℓ)).ncard : ℝ) := by
          rw [mul_pow]; ring
  have hsum_split :
      (1 / H) * (∑ K ∈ A_good, (classGroupTorsionCard K.1 ℓ : ℝ)) ≤
        (C_tFW * (2 : ℝ) ^ ((1 : ℝ) / 2 + δ₁) / c₁) *
          (Q ^ ((1 : ℝ) / 2 + δ₁) * Real.log Z / (H * Z)) * (A_good.card : ℝ) +
        (C_tFW * (2 : ℝ) ^ ((1 : ℝ) / 2 + δ₁) / c₁ ^ 2) *
          (Q ^ ((1 : ℝ) / 2 + δ₁) * (Real.log Z) ^ 2 / (H * Z ^ 2)) *
          (∑ K ∈ A_good, ((relDegOnePowerGenSet k K.1 ℓ (c_tFW * Z ^ ℓ)).ncard : ℝ)) := by
    have hle := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hle
    calc (1 / H) * (∑ K ∈ A_good, (classGroupTorsionCard K.1 ℓ : ℝ))
        ≤ (1 / H) * ((A_good.card : ℝ) * ((C_tFW * (2 : ℝ) ^ ((1 : ℝ) / 2 + δ₁) / c₁) *
              (Q ^ ((1 : ℝ) / 2 + δ₁) * Real.log Z / Z)) +
            (C_tFW * (2 : ℝ) ^ ((1 : ℝ) / 2 + δ₁) / c₁ ^ 2) *
              (Q ^ ((1 : ℝ) / 2 + δ₁) * (Real.log Z) ^ 2 / Z ^ 2) *
              (∑ K ∈ A_good, ((relDegOnePowerGenSet k K.1 ℓ (c_tFW * Z ^ ℓ)).ncard : ℝ))) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = _ := by ring
  have hHZ : H * Z = Q ^ ((1 : ℝ) / 2 + 4 * δ₁) := by
    dsimp only [Z]; field_simp [hH_pos.ne']
  have hQ_ratio : Q ^ ((1 : ℝ) / 2 + δ₁) / (H * Z) = 1 / Q ^ (3 * δ₁) := by
    rw [hHZ, div_eq_div_iff (Real.rpow_pos_of_pos hQ_pos _).ne' (Real.rpow_pos_of_pos hQ_pos _).ne',
      one_mul, ← Real.rpow_add hQ_pos]
    congr 1; ring
  have hpart1 :
      (C_tFW * (2 : ℝ) ^ ((1 : ℝ) / 2 + δ₁) / c₁) *
          (Q ^ ((1 : ℝ) / 2 + δ₁) * Real.log Z / (H * Z)) * (A_good.card : ℝ) ≤
        (1 / 2) * (A_good.card : ℝ) := by
    have hcoeff :
        (C_tFW * (2 : ℝ) ^ ((1 : ℝ) / 2 + δ₁) / c₁) *
            (Q ^ ((1 : ℝ) / 2 + δ₁) * Real.log Z / (H * Z)) ≤ 1 / 2 := by
      have hrw : Q ^ ((1 : ℝ) / 2 + δ₁) * Real.log Z / (H * Z) =
          Real.log Z / Q ^ (3 * δ₁) := by
        rw [mul_div_right_comm, hQ_ratio, one_div_mul_eq_div]
      rw [hrw]
      exact (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hlogZ_le (Real.rpow_nonneg hQ_pos.le _)) (by positivity)).trans
        hsmall
    exact mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _)
  have hR_ge : 1 ≤ R := by dsimp only [R]; omega
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hℓα : (ℓ : ℝ) * α_avg = ((R - 1 : ℕ) : ℝ) + 2 + δ₁ := by
    have hR1 : ((R - 1 : ℕ) : ℝ) = (ℓ : ℝ) * ((d - 1 : ℕ) : ℝ) := by
      dsimp only [R]
      rw [Nat.add_sub_cancel, Nat.cast_mul]
    dsimp only [α_avg]
    rw [hR1]
    field_simp [hℓ_pos.ne']
  have hZ_pow_avg :
      (c_tFW * Z ^ ℓ) ^ α_avg / Z ^ 2 = c_tFW ^ α_avg * (Z ^ (R - 1) * Z ^ δ₁) := by
    rw [Real.mul_rpow hc_tFW.le (pow_nonneg hZ_pos.le ℓ), ← Real.rpow_natCast Z ℓ,
      ← Real.rpow_mul hZ_pos.le, hℓα, mul_div_assoc]
    congr 1
    rw [← Real.rpow_natCast Z 2, ← Real.rpow_sub hZ_pos,
      show (((R - 1 : ℕ) : ℝ) + 2 + δ₁ - (2 : ℕ)) = ((R - 1 : ℕ) : ℝ) + δ₁ by push_cast; ring,
      Real.rpow_add hZ_pos, Real.rpow_natCast]
  have hZ_delta : Z ^ δ₁ ≤ Q ^ δ₁ := Real.rpow_le_rpow hZ_pos.le hZQ hδ₁.le
  have hlogZ_sq : (Real.log Z) ^ 2 ≤ C_log2 * Q ^ (2 * δ₁) :=
    (pow_le_pow_left₀ hlogZ_pos.le hlogZ_le 2).trans hlog2
  have hQ_pow_R :
      Q ^ ((1 : ℝ) / 2 + δ₁) * (C_log2 * Q ^ (2 * δ₁)) * (Z ^ (R - 1) * Q ^ δ₁) / H =
        C_log2 * (Q ^ ((R : ℝ) / 2 + 4 * (R : ℝ) * δ₁) / H ^ R) := by
    have hR_sub : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by
      rw [Nat.cast_sub hR_ge, Nat.cast_one]
    have hZ_expand : Z ^ (R - 1) =
        Q ^ (((R : ℝ) - 1) * ((1 : ℝ) / 2 + 4 * δ₁)) / H ^ (R - 1) := by
      dsimp only [Z]
      rw [div_pow, ← Real.rpow_natCast _ (R - 1), ← Real.rpow_mul hQ_pos.le, hR_sub, mul_comm]
    have hH_pow : H * H ^ (R - 1) = H ^ R := by
      rw [← pow_succ', Nat.sub_add_cancel hR_ge]
    rw [hZ_expand]
    have hQ_comb :
        Q ^ ((1 : ℝ) / 2 + δ₁) * Q ^ (2 * δ₁) *
            Q ^ (((R : ℝ) - 1) * ((1 : ℝ) / 2 + 4 * δ₁)) * Q ^ δ₁ =
          Q ^ ((R : ℝ) / 2 + 4 * (R : ℝ) * δ₁) := by
      rw [← Real.rpow_add hQ_pos, ← Real.rpow_add hQ_pos, ← Real.rpow_add hQ_pos]
      congr 1; ring
    calc Q ^ ((1 : ℝ) / 2 + δ₁) * (C_log2 * Q ^ (2 * δ₁)) *
            (Q ^ (((R : ℝ) - 1) * ((1 : ℝ) / 2 + 4 * δ₁)) / H ^ (R - 1) * Q ^ δ₁) / H
        = C_log2 * ((Q ^ ((1 : ℝ) / 2 + δ₁) * Q ^ (2 * δ₁) *
            Q ^ (((R : ℝ) - 1) * ((1 : ℝ) / 2 + 4 * δ₁)) * Q ^ δ₁) / (H * H ^ (R - 1))) := by
          ring
      _ = C_log2 * (Q ^ ((R : ℝ) / 2 + 4 * (R : ℝ) * δ₁) / H ^ R) := by
          rw [hQ_comb, hH_pow]
  have hQ_eps : Q ^ ((R : ℝ) / 2 + 4 * (R : ℝ) * δ₁) ≤ Q ^ ((R : ℝ) / 2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hQ (by linarith)
  have hpart2 :
      (C_tFW * (2 : ℝ) ^ ((1 : ℝ) / 2 + δ₁) / c₁ ^ 2) *
          (Q ^ ((1 : ℝ) / 2 + δ₁) * (Real.log Z) ^ 2 / (H * Z ^ 2)) *
          (∑ K ∈ A_good, ((relDegOnePowerGenSet k K.1 ℓ (c_tFW * Z ^ ℓ)).ncard : ℝ)) ≤
        C_good * (Q ^ ((R : ℝ) / 2 + ε) / H ^ R) := by
    calc (C_tFW * (2 : ℝ) ^ ((1 : ℝ) / 2 + δ₁) / c₁ ^ 2) *
            (Q ^ ((1 : ℝ) / 2 + δ₁) * (Real.log Z) ^ 2 / (H * Z ^ 2)) *
            (∑ K ∈ A_good, ((relDegOnePowerGenSet k K.1 ℓ (c_tFW * Z ^ ℓ)).ncard : ℝ))
        ≤ (C_tFW * (2 : ℝ) ^ ((1 : ℝ) / 2 + δ₁) / c₁ ^ 2) *
            (Q ^ ((1 : ℝ) / 2 + δ₁) * (Real.log Z) ^ 2 / (H * Z ^ 2)) *
            (C_avg * (c_tFW * Z ^ ℓ) ^ α_avg) :=
          mul_le_mul_of_nonneg_left havg (by positivity)
      _ = (C_tFW * (2 : ℝ) ^ ((1 : ℝ) / 2 + δ₁) / c₁ ^ 2) * C_avg *
            (Q ^ ((1 : ℝ) / 2 + δ₁) * (Real.log Z) ^ 2 *
              ((c_tFW * Z ^ ℓ) ^ α_avg / Z ^ 2) / H) := by
          ring
      _ = (C_tFW * (2 : ℝ) ^ ((1 : ℝ) / 2 + δ₁) / c₁ ^ 2) * C_avg * c_tFW ^ α_avg *
            (Q ^ ((1 : ℝ) / 2 + δ₁) * (Real.log Z) ^ 2 * (Z ^ (R - 1) * Z ^ δ₁) / H) := by
          rw [hZ_pow_avg]; ring
      _ ≤ (C_tFW * (2 : ℝ) ^ ((1 : ℝ) / 2 + δ₁) / c₁ ^ 2) * C_avg * c_tFW ^ α_avg *
            (Q ^ ((1 : ℝ) / 2 + δ₁) * (C_log2 * Q ^ (2 * δ₁)) * (Z ^ (R - 1) * Q ^ δ₁) / H) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine div_le_div_of_nonneg_right ?_ hH_pos.le
          exact mul_le_mul (mul_le_mul_of_nonneg_left hlogZ_sq (by positivity))
            (mul_le_mul_of_nonneg_left hZ_delta (by positivity)) (by positivity) (by positivity)
      _ = C_good * (Q ^ ((R : ℝ) / 2 + 4 * (R : ℝ) * δ₁) / H ^ R) := by
          rw [hQ_pow_R]; dsimp only [C_good]; ring
      _ ≤ C_good * (Q ^ ((R : ℝ) / 2 + ε) / H ^ R) := by
          gcongr
  linarith

/-- **Upper bound on the high-torsion level set `highTorsionSet S ℓ Q H`**:
for any base number field `k`, ambient field `Ω / k`, `d ≥ 2`, `ℓ ≥ 2`, family `F` equal to
either `NumberField.galoisGroupFamily k Ω d ⊤` or `NumberField.extFamily k Ω d` (with `d` prime),
and `ε > 0`, using `NumberField.lemkeOliverThornerZaman_relDegOnePrimeCount`, with
`R = ℓ * (d - 1) + 1`, there exists `C > 0` depending only on `k`, `d`, `ℓ`, `ε` such that for
every subfamily `S ⊆ F` and all `Q ≥ 1`, `H ≥ 1`,
$$|A_\ell(Q; H)| \le C \min\{|\mathcal{S}(Q)|,\, Q^{R / 2 + \varepsilon} / H^R\}.$$ -/
theorem exists_ncard_highTorsionSet_le
    (k : Type u) (Ω : Type v) [Field k] [NumberField k] [Field Ω] [Algebra k Ω]
    {d ℓ : ℕ} (hd : 2 ≤ d) (hℓ : 2 ≤ ℓ)
    (F : Set {L : IntermediateField k Ω // FiniteDimensional k L})
    (hF : F = NumberField.galoisGroupFamily k Ω d ⊤ ∨
      (d.Prime ∧ F = NumberField.extFamily k Ω d))
    {ε : ℝ} (hε : 0 < ε) :
    let R : ℕ := ℓ * (d - 1) + 1
    ∃ C > (0 : ℝ), ∀ (S : Set {L : IntermediateField k Ω // FiniteDimensional k L}), S ⊆ F →
      ∀ {Q H : ℝ}, 1 ≤ Q → 1 ≤ H →
        ((highTorsionSet S ℓ Q H).ncard : ℝ) ≤
          C * min ((NumberField.dyadicDiscrWindow S Q).ncard : ℝ)
            (Q ^ ((R : ℝ) / 2 + ε) / H ^ R) := by
  classical
  intro R
  have hR_ge : 3 ≤ R := by
    have hmul : 2 ≤ ℓ * (d - 1) := by
      calc 2 = 2 * 1 := by norm_num
        _ ≤ ℓ * (d - 1) := Nat.mul_le_mul hℓ (by omega)
    dsimp only [R]; omega
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  have hF_ext : F ⊆ NumberField.extFamily k Ω d := by
    rcases hF with rfl | ⟨_, rfl⟩
    · exact NumberField.galoisGroupFamily_subset_extFamily k Ω d ⊤
    · exact Set.Subset.rfl
  have hF_lotz :
      (∃ G : Subgroup (Equiv.Perm (Fin d)),
          (G = ⊤ ∨ (d.Prime ∧ MulAction.IsPretransitive G (Fin d))) ∧
          F = NumberField.galoisGroupFamily k Ω d G) ∨
        (d.Prime ∧ F = NumberField.extFamily k Ω d) := by
    rcases hF with rfl | h
    · exact Or.inl ⟨⊤, Or.inl rfl, rfl⟩
    · exact Or.inr h
  let δ₁ : ℝ := min (ε / (4 * (R : ℝ))) (1 / 8)
  have hδ₁_pos : 0 < δ₁ := lt_min (by positivity) (by norm_num)
  have hδ₁_le8 : δ₁ ≤ 1 / 8 := min_le_right _ _
  have h4R_δ₁ : 4 * (R : ℝ) * δ₁ ≤ ε := by
    have hle : δ₁ ≤ ε / (4 * (R : ℝ)) := min_le_left _ _
    calc 4 * (R : ℝ) * δ₁ ≤ 4 * (R : ℝ) * (ε / (4 * (R : ℝ))) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hδ₁_lotz : δ₁ ≤ 1 / 2 := hδ₁_le8.trans (by norm_num)
  obtain ⟨c₁, hc₁_pos, hLOTZ_all⟩ :=
    NumberField.lemkeOliverThornerZaman_relDegOnePrimeCount k Ω d hd F hF_lotz
  obtain ⟨C_LOTZ, hC_LOTZ, hLOTZ_bd⟩ := hLOTZ_all δ₁ hδ₁_pos hδ₁_lotz
  obtain ⟨c_tFW, hc_tFW, htFW_all⟩ :=
    exists_classGroupTorsionCard_le_of_mem_extFamily k Ω hd hℓ hF_ext
  obtain ⟨C_tFW, hC_tFW, htFW⟩ := htFW_all hδ₁_pos
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  obtain ⟨C_avg, hC_avg, havg⟩ := exists_finset_sum_ncard_relDegOnePowerGenSet_le k Ω
    (d := d) (ℓ := ℓ) (by omega) (by omega) (ε := δ₁ / (ℓ : ℝ)) (div_pos hδ₁_pos hℓ_pos)
  let D : ℕ := d * Module.finrank ℚ k
  obtain ⟨C_Lan, hC_Lan, hLan_all⟩ := exists_classGroupTorsionCard_le_discr_rpow D hδ₁_pos
  obtain ⟨C_HM, hC_HM, hHM⟩ := NumberField.exists_ncard_dyadicDiscrWindow_le_pow k d
  obtain ⟨C_log2, hC_log2, hlog2_all⟩ :=
    exists_log_rpow_le_mul_rpow (M := 2) (η := 2 * δ₁) (by norm_num) (by positivity)
  let C'_Lan : ℝ := C_Lan * (2 : ℝ) ^ ((1 : ℝ) / 2 + δ₁)
  have hC'_Lan : 0 < C'_Lan := by positivity
  let M_exp : ℝ := (42 * (d.factorial : ℝ) ^ 2) / δ₁
  have hM_nn : 0 ≤ M_exp := by positivity
  obtain ⟨Q_c, hQc_ge, hQc_bd⟩ := exists_rpow_ge_log_rpow_threshold
    (c := C'_Lan⁻¹) (η := 3 * δ₁) (M := M_exp) (inv_pos.mpr hC'_Lan) (by positivity) hM_nn
  let c_d : ℝ := c₁ / (2 * C_tFW * (2 : ℝ) ^ ((1 : ℝ) / 2 + δ₁))
  have hc_d : 0 < c_d := by positivity
  obtain ⟨Q_d, hQd_ge, hQd_bd⟩ := exists_rpow_ge_log_rpow_threshold
    (c := c_d) (η := 3 * δ₁) (M := 1) hc_d (by positivity) zero_le_one
  let B₀ : ℝ := max 2 (c_tFW⁻¹ ^ (1 / (ℓ : ℝ)))
  have hB₀_pos : 0 < B₀ := lt_of_lt_of_le two_pos (le_max_left _ _)
  let Q_ab : ℝ := (max 1 (B₀ * C'_Lan)) ^ (1 / (3 * δ₁))
  let Q₀ : ℝ := max (max Q_c Q_d) (max 2 Q_ab)
  have hQ₀_ge2 : 2 ≤ Q₀ := (le_max_left 2 Q_ab).trans (le_max_right _ _)
  have hQ₀_pos : 0 < Q₀ := by linarith
  let α_avg : ℝ := ((d - 1 : ℕ) : ℝ) + 2 / (ℓ : ℝ) + δ₁ / (ℓ : ℝ)
  let C_exc : ℝ := C_LOTZ * C'_Lan ^ R
  let C_good : ℝ :=
    (C_tFW * (2 : ℝ) ^ ((1 : ℝ) / 2 + δ₁) / c₁ ^ 2) * C_avg * c_tFW ^ α_avg * C_log2
  let C_small : ℝ :=
    C_HM * Q₀ ^ (D * (D + 1)) * (C'_Lan * Q₀ ^ ((1 : ℝ) / 2 + δ₁)) ^ R
  let C : ℝ := max 1 (max (2 * (C_exc + C_good)) C_small)
  have hC_ge1 : 1 ≤ C := le_max_left _ _
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC_ge1
  refine ⟨C, hC_pos, fun S hSF {Q H} hQ hH ↦ ?_⟩
  rw [mul_min_of_nonneg _ _ hC_pos.le]
  refine le_min ?_ ?_
  · have htriv : ((highTorsionSet S ℓ Q H).ncard : ℝ) ≤
        ((NumberField.dyadicDiscrWindow S Q).ncard : ℝ) := by
      exact_mod_cast ncard_highTorsionSet_le_ncard_dyadicDiscrWindow S ℓ Q H
    calc ((highTorsionSet S ℓ Q H).ncard : ℝ)
        ≤ 1 * ((NumberField.dyadicDiscrWindow S Q).ncard : ℝ) := by simpa using htriv
      _ ≤ C * ((NumberField.dyadicDiscrWindow S Q).ncard : ℝ) :=
          mul_le_mul_of_nonneg_right hC_ge1 (Nat.cast_nonneg _)
  · have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
    have hH_pos : 0 < H := lt_of_lt_of_le zero_lt_one hH
    set A := highTorsionSet S ℓ Q H
    rcases A.eq_empty_or_nonempty with hA_emp | ⟨K₀, hK₀⟩
    · rw [hA_emp, Set.ncard_empty, Nat.cast_zero]
      positivity
    · have hLan_win : ∀ K ∈ NumberField.dyadicDiscrWindow S Q,
          (classGroupTorsionCard K.1 ℓ : ℝ) ≤ C'_Lan * Q ^ ((1 : ℝ) / 2 + δ₁) := by
        intro K hK
        obtain ⟨hKS, _, hle2Q⟩ := NumberField.mem_dyadicDiscrWindow_iff.mp hK
        have _ : IsScalarTower ℚ k K.1 := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
        have hfinK : Module.finrank ℚ K.1 = D := by
          rw [← Module.finrank_mul_finrank ℚ k K.1,
            NumberField.mem_extFamily_iff.mp (hF_ext (hSF hKS)), mul_comm]
        have h1 := (hLan_all K.1 ℓ hfinK).1.trans (hLan_all K.1 ℓ hfinK).2
        have h2 : |(NumberField.discr K.1 : ℝ)| ^ ((1 : ℝ) / 2 + δ₁) ≤
            (2 : ℝ) ^ ((1 : ℝ) / 2 + δ₁) * Q ^ ((1 : ℝ) / 2 + δ₁) := by
          rw [← Real.mul_rpow (by positivity) hQ_pos.le]
          exact Real.rpow_le_rpow (abs_nonneg _) hle2Q (by positivity)
        calc (classGroupTorsionCard K.1 ℓ : ℝ)
            ≤ C_Lan * |(NumberField.discr K.1 : ℝ)| ^ ((1 : ℝ) / 2 + δ₁) := h1
          _ ≤ C_Lan * ((2 : ℝ) ^ ((1 : ℝ) / 2 + δ₁) * Q ^ ((1 : ℝ) / 2 + δ₁)) :=
              mul_le_mul_of_nonneg_left h2 hC_Lan.le
          _ = C'_Lan * Q ^ ((1 : ℝ) / 2 + δ₁) := by dsimp only [C'_Lan]; ring
      have hH_le : H ≤ C'_Lan * Q ^ ((1 : ℝ) / 2 + δ₁) :=
        (mem_highTorsionSet_iff.mp hK₀).2.trans
          (hLan_win K₀ (mem_highTorsionSet_iff.mp hK₀).1)
      by_cases hQ_lt : Q < Q₀
      · have hA_HM : (A.ncard : ℝ) ≤ C_HM * Q₀ ^ (D * (D + 1)) := by
          have h1 : (A.ncard : ℝ) ≤ ((NumberField.dyadicDiscrWindow S Q).ncard : ℝ) := by
            exact_mod_cast ncard_highTorsionSet_le_ncard_dyadicDiscrWindow S ℓ Q H
          have h2 := hHM S Q (hSF.trans hF_ext) hQ
          have h3 : Q ^ (D * (D + 1)) ≤ Q₀ ^ (D * (D + 1)) :=
            pow_le_pow_left₀ hQ_pos.le hQ_lt.le _
          exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hC_HM.le))
        have hH_Q₀ : H ≤ C'_Lan * Q₀ ^ ((1 : ℝ) / 2 + δ₁) :=
          hH_le.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hQ_pos.le hQ_lt.le (by positivity)) hC'_Lan.le)
        have hHR_le : H ^ R ≤ (C'_Lan * Q₀ ^ ((1 : ℝ) / 2 + δ₁)) ^ R :=
          pow_le_pow_left₀ hH_pos.le hH_Q₀ R
        have h1_Q : (1 : ℝ) ≤ Q ^ ((R : ℝ) / 2 + ε) := Real.one_le_rpow hQ (by positivity)
        have h1_ratio : (1 : ℝ) ≤
            (C'_Lan * Q₀ ^ ((1 : ℝ) / 2 + δ₁)) ^ R / H ^ R :=
          (one_le_div (pow_pos hH_pos R)).mpr hHR_le
        calc (A.ncard : ℝ)
            ≤ (C_HM * Q₀ ^ (D * (D + 1))) * 1 := by simpa using hA_HM
          _ ≤ (C_HM * Q₀ ^ (D * (D + 1))) *
                (((C'_Lan * Q₀ ^ ((1 : ℝ) / 2 + δ₁)) ^ R / H ^ R) * Q ^ ((R : ℝ) / 2 + ε)) :=
              mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le h1_ratio h1_Q)
                (by positivity)
          _ = C_small * (Q ^ ((R : ℝ) / 2 + ε) / H ^ R) := by dsimp only [C_small]; ring
          _ ≤ C * (Q ^ ((R : ℝ) / 2 + ε) / H ^ R) :=
              mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
                (by positivity)
      · have hQ_ge : Q₀ ≤ Q := le_of_not_gt hQ_lt
        obtain ⟨E, hE_sub, hE_card, hE_bd⟩ := hLOTZ_bd S hSF Q hQ
        have hE_fin : E.Finite := (NumberField.finite_dyadicDiscrWindow F Q).subset hE_sub
        have hA_fin : A.Finite := finite_highTorsionSet S ℓ Q H
        let A_fin := hA_fin.toFinset
        let A_exc := A_fin.filter (· ∈ hE_fin.toFinset)
        let A_good := A_fin.filter (· ∉ hE_fin.toFinset)
        have hA_card : (A.ncard : ℝ) = (A_fin.card : ℝ) := by
          rw [Set.ncard_eq_toFinset_card A hA_fin]
        have hA_le_sum :
            (A.ncard : ℝ) ≤ (1 / H) * (∑ K ∈ A_fin, (classGroupTorsionCard K.1 ℓ : ℝ)) := by
          rw [hA_card]
          have hsum : (A_fin.card : ℝ) * H ≤
              ∑ K ∈ A_fin, (classGroupTorsionCard K.1 ℓ : ℝ) := by
            calc (A_fin.card : ℝ) * H
                = ∑ _K ∈ A_fin, H := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ∑ K ∈ A_fin, (classGroupTorsionCard K.1 ℓ : ℝ) :=
                  Finset.sum_le_sum fun K hK ↦
                    (mem_highTorsionSet_iff.mp (hA_fin.mem_toFinset.mp hK)).2
          calc (A_fin.card : ℝ)
              = (1 / H) * ((A_fin.card : ℝ) * H) := by field_simp [hH_pos.ne']
            _ ≤ (1 / H) * (∑ K ∈ A_fin, (classGroupTorsionCard K.1 ℓ : ℝ)) :=
                mul_le_mul_of_nonneg_left hsum (by positivity)
        have hsplit :
            (∑ K ∈ A_fin, (classGroupTorsionCard K.1 ℓ : ℝ)) =
              (∑ K ∈ A_exc, (classGroupTorsionCard K.1 ℓ : ℝ)) +
                (∑ K ∈ A_good, (classGroupTorsionCard K.1 ℓ : ℝ)) :=
          (Finset.sum_filter_add_sum_filter_not A_fin (· ∈ hE_fin.toFinset) _).symm
        set Z : ℝ := Q ^ ((1 : ℝ) / 2 + 4 * δ₁) / H
        have hZ_lo : Q ^ (3 * δ₁) / C'_Lan ≤ Z := by
          calc Q ^ (3 * δ₁) / C'_Lan
              = Q ^ ((1 : ℝ) / 2 + 4 * δ₁) / (C'_Lan * Q ^ ((1 : ℝ) / 2 + δ₁)) := by
                rw [div_eq_div_iff hC'_Lan.ne' (by positivity)]
                calc Q ^ (3 * δ₁) * (C'_Lan * Q ^ ((1 : ℝ) / 2 + δ₁))
                    = C'_Lan * (Q ^ (3 * δ₁) * Q ^ ((1 : ℝ) / 2 + δ₁)) := by ring
                  _ = C'_Lan * Q ^ ((1 : ℝ) / 2 + 4 * δ₁) := by
                      rw [← Real.rpow_add hQ_pos]; congr 2; ring
                  _ = Q ^ ((1 : ℝ) / 2 + 4 * δ₁) * C'_Lan := by ring
            _ ≤ Q ^ ((1 : ℝ) / 2 + 4 * δ₁) / H :=
                div_le_div_of_nonneg_left (by positivity) hH_pos hH_le
        have hZQ : Z ≤ Q := by
          have h1 : Q ^ ((1 : ℝ) / 2 + 4 * δ₁) ≤ Q := by
            simpa [Real.rpow_one] using
              Real.rpow_le_rpow_of_exponent_le hQ (by linarith : (1 : ℝ) / 2 + 4 * δ₁ ≤ 1)
          exact (div_le_self (by positivity) hH).trans h1
        have hQ_ab : B₀ ≤ Q ^ (3 * δ₁) / C'_Lan := by
          have hge_ab : Q_ab ≤ Q := (le_max_right 2 Q_ab).trans ((le_max_right _ _).trans hQ_ge)
          have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hge_ab
            (by positivity : 0 ≤ 3 * δ₁)
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity),
            Real.rpow_one] at hpow
          exact (le_div_iff₀ hC'_Lan).mpr ((le_max_right 1 _).trans hpow)
        have hZ2 : 2 ≤ Z := ((le_max_left _ _).trans hQ_ab).trans hZ_lo
        have hZ_ctFW : 1 ≤ c_tFW * Z ^ ℓ := by
          have h1 : c_tFW⁻¹ ^ (1 / (ℓ : ℝ)) ≤ Z :=
            ((le_max_right _ _).trans hQ_ab).trans hZ_lo
          have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (inv_nonneg.mpr hc_tFW.le) _) h1
            hℓ_pos.le
          rw [← Real.rpow_mul (inv_nonneg.mpr hc_tFW.le), one_div_mul_cancel hℓ_pos.ne',
            Real.rpow_one, Real.rpow_natCast] at h2
          calc (1 : ℝ) = c_tFW * c_tFW⁻¹ := (mul_inv_cancel₀ hc_tFW.ne').symm
            _ ≤ c_tFW * Z ^ ℓ := mul_le_mul_of_nonneg_left h2 hc_tFW.le
        have hR1_δ₁ : ((R : ℝ) + 1) * δ₁ ≤ ε := by
          have h3R : (R : ℝ) + 1 ≤ 4 * (R : ℝ) := by
            have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : 1 ≤ R)
            linarith
          exact (mul_le_mul_of_nonneg_right h3R hδ₁_pos.le).trans h4R_δ₁
        have hexc_bd :
            (1 / H) * (∑ K ∈ A_exc, (classGroupTorsionCard K.1 ℓ : ℝ)) ≤
              C_exc * (Q ^ ((R : ℝ) / 2 + ε) / H ^ R) :=
          sum_classGroupTorsionCard_inter_exceptional_le (by omega : 1 ≤ R) hQ hH_pos hC_LOTZ
            hC'_Lan hH_le hR1_δ₁ A_fin E hE_fin hE_card
            (fun K hK ↦ hLan_win K (mem_highTorsionSet_iff.mp (hA_fin.mem_toFinset.mp hK)).1)
        have hlog2 : (Real.log Q) ^ 2 ≤ C_log2 * Q ^ (2 * δ₁) := by
          simpa [Real.rpow_two] using hlog2_all hQ
        have hsmall : (C_tFW * (2 : ℝ) ^ ((1 : ℝ) / 2 + δ₁) / c₁) *
            (Real.log Q / Q ^ (3 * δ₁)) ≤ 1 / 2 := by
          have hQ_ge_Qd : Q_d ≤ Q := (le_max_right Q_c Q_d).trans ((le_max_left _ _).trans hQ_ge)
          have hlog_bd : Real.log Q ≤ c_d * Q ^ (3 * δ₁) := by
            have h1 := hQd_bd hQ_ge_Qd
            rw [Real.rpow_one] at h1
            exact (Real.log_le_log hQ_pos (by linarith)).trans h1
          have hdiv : Real.log Q / Q ^ (3 * δ₁) ≤ c_d :=
            (div_le_iff₀ (Real.rpow_pos_of_pos hQ_pos _)).mpr hlog_bd
          calc (C_tFW * (2 : ℝ) ^ ((1 : ℝ) / 2 + δ₁) / c₁) * (Real.log Q / Q ^ (3 * δ₁))
              ≤ (C_tFW * (2 : ℝ) ^ ((1 : ℝ) / 2 + δ₁) / c₁) * c_d :=
                mul_le_mul_of_nonneg_left hdiv (by positivity)
            _ = 1 / 2 := by
                dsimp only [c_d]
                field_simp [hc₁_pos.ne', hC_tFW.ne', (Real.rpow_pos_of_pos two_pos _).ne']
        have hAgood_sub_A : ∀ K ∈ A_good, K ∈ A := fun K hK ↦
          hA_fin.mem_toFinset.mp (Finset.mem_filter.mp hK).1
        have hAgood_not_E : ∀ K ∈ A_good, K ∉ E := fun K hK hKE ↦
          (Finset.mem_filter.mp hK).2 (hE_fin.mem_toFinset.mpr hKE)
        have hAgood_discr : ∀ K ∈ A_good, |(NumberField.discr K.1 : ℝ)| ≤ 2 * Q := fun K hK ↦
          (NumberField.mem_dyadicDiscrWindow_iff.mp
            (mem_highTorsionSet_iff.mp (hAgood_sub_A K hK)).1).2.2
        have hAgood_π : ∀ K ∈ A_good,
            c₁ * Z / Real.log Z ≤ NumberField.relDegOnePrimeCount k K.1 Z := fun K hK ↦ by
          have hKw := (mem_highTorsionSet_iff.mp (hAgood_sub_A K hK)).1
          have hKS := (NumberField.mem_dyadicDiscrWindow_iff.mp hKw).1
          have h3 : (3 : ℝ) ≤ |(NumberField.discr K.1 : ℝ)| :=
            NumberField.three_le_abs_discr_of_mem_extFamily hd (hF_ext (hSF hKS))
          have hlog_nn : 0 ≤ Real.log |(NumberField.discr K.1 : ℝ)| :=
            Real.log_nonneg (by linarith)
          have hlog_le : Real.log |(NumberField.discr K.1 : ℝ)| ≤ Real.log (2 * Q) :=
            Real.log_le_log (by linarith) (hAgood_discr K hK)
          have hQ_ge_Qc : Q_c ≤ Q := (le_max_left Q_c Q_d).trans ((le_max_left _ _).trans hQ_ge)
          have hZ_thr : (Real.log |(NumberField.discr K.1 : ℝ)|) ^ M_exp ≤ Z := by
            calc (Real.log |(NumberField.discr K.1 : ℝ)|) ^ M_exp
                ≤ (Real.log (2 * Q)) ^ M_exp := Real.rpow_le_rpow hlog_nn hlog_le hM_nn
              _ ≤ C'_Lan⁻¹ * Q ^ (3 * δ₁) := hQc_bd hQ_ge_Qc
              _ = Q ^ (3 * δ₁) / C'_Lan := by rw [inv_mul_eq_div]
              _ ≤ Z := hZ_lo
          exact hE_bd K ⟨hKw, hAgood_not_E K hK⟩ Z hZ_thr
        have hAgood_tFW : ∀ K ∈ A_good,
            (classGroupTorsionCard K.1 ℓ : ℝ) ≤
              C_tFW * (|(NumberField.discr K.1 : ℝ)| ^ ((1 : ℝ) / 2 + δ₁) /
                    NumberField.relDegOnePrimeCount k K.1 Z +
                  |(NumberField.discr K.1 : ℝ)| ^ ((1 : ℝ) / 2 + δ₁) *
                    ((relDegOnePowerGenSet k K.1 ℓ (c_tFW * Z ^ ℓ)).ncard : ℝ) /
                    (NumberField.relDegOnePrimeCount k K.1 Z) ^ 2) := fun K hK ↦ by
          have hKw := (mem_highTorsionSet_iff.mp (hAgood_sub_A K hK)).1
          have hKF : K ∈ F := hSF (NumberField.mem_dyadicDiscrWindow_iff.mp hKw).1
          have hπ_pos : 0 < NumberField.relDegOnePrimeCount k K.1 Z :=
            lt_of_lt_of_le (by have := Real.log_pos (by linarith : (1 : ℝ) < Z); positivity)
              (hAgood_π K hK)
          exact htFW K hKF (by linarith) hπ_pos
        have hAgood_avg :
            (∑ K ∈ A_good, ((relDegOnePowerGenSet k K.1 ℓ (c_tFW * Z ^ ℓ)).ncard : ℝ)) ≤
              C_avg * (c_tFW * Z ^ ℓ) ^ α_avg := by
          refine havg A_good (fun K hK ↦ ?_) hZ_ctFW
          have hKw := (mem_highTorsionSet_iff.mp (hAgood_sub_A K (Finset.mem_coe.mp hK))).1
          exact hF_ext (hSF (NumberField.mem_dyadicDiscrWindow_iff.mp hKw).1)
        have hgood_bd :
            (1 / H) * (∑ K ∈ A_good, (classGroupTorsionCard K.1 ℓ : ℝ)) ≤
              (1 / 2) * (A_good.card : ℝ) + C_good * (Q ^ ((R : ℝ) / 2 + ε) / H ^ R) :=
          sum_classGroupTorsionCard_good_le hℓ hQ hH hδ₁_pos hc₁_pos hc_tFW hC_tFW hC_avg
            hC_log2 h4R_δ₁ hlog2 hsmall A_good hAgood_discr hZ2 hZQ hAgood_π hAgood_tFW hAgood_avg
        have hgood_card_le : (A_good.card : ℝ) ≤ (A.ncard : ℝ) := by
          rw [hA_card]
          exact_mod_cast Finset.card_filter_le A_fin _
        have hcomb : (A.ncard : ℝ) ≤
            (1 / 2) * (A.ncard : ℝ) + (C_exc + C_good) * (Q ^ ((R : ℝ) / 2 + ε) / H ^ R) := by
          calc (A.ncard : ℝ)
              ≤ (1 / H) * ((∑ K ∈ A_exc, (classGroupTorsionCard K.1 ℓ : ℝ)) +
                  (∑ K ∈ A_good, (classGroupTorsionCard K.1 ℓ : ℝ))) := by
                rwa [← hsplit]
            _ = (1 / H) * (∑ K ∈ A_exc, (classGroupTorsionCard K.1 ℓ : ℝ)) +
                  (1 / H) * (∑ K ∈ A_good, (classGroupTorsionCard K.1 ℓ : ℝ)) := by ring
            _ ≤ C_exc * (Q ^ ((R : ℝ) / 2 + ε) / H ^ R) +
                  ((1 / 2) * (A_good.card : ℝ) + C_good * (Q ^ ((R : ℝ) / 2 + ε) / H ^ R)) :=
                add_le_add hexc_bd hgood_bd
            _ ≤ (1 / 2) * (A.ncard : ℝ) +
                  (C_exc + C_good) * (Q ^ ((R : ℝ) / 2 + ε) / H ^ R) := by linarith
        have hfinal : (A.ncard : ℝ) ≤ 2 * (C_exc + C_good) * (Q ^ ((R : ℝ) / 2 + ε) / H ^ R) := by
          linarith
        exact hfinal.trans (mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))

end HighTorsionBound

end Papers.arxiv_2309_07204
