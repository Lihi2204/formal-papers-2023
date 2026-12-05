module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charalampos Magiatis, "Ideals with
   approximate unit in semicrossed products", arXiv:2301.04380,
   https://arxiv.org/abs/2301.04380v1, DOI: https://doi.org/10.4153/s0008439523000711. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Papers.arxiv_2301_04380.LeftApproximateUnit
public import Papers.arxiv_2301_04380.RightApproximateUnit

import PaperLib.Topology.ContinuousMap.Cocompact.Density
import PaperLib.Topology.ContinuousMap.Cocompact.Order

/-!
# Two-Sided Approximate Units, Automatic Contractivity, and Dynamical Witnesses

Characterization of associated ideals $\mathcal{I} \sim \{X_n\}_{n=0}^\infty$ in the semicrossed
product $C_0(X) \times_\phi \mathbb{Z}_+$ admitting a bounded (equivalently, contractive)
two-sided approximate unit, automatic contractivity of one-sided and two-sided approximate units,
existence of a global contractive approximate unit on $C_0(X) \times_\phi \mathbb{Z}_+$, and
concrete infinite dynamical system witnesses, formalized in Lean with standard axioms:

1. **Two-sided approximate units**: Whenever $X_n = X_{n+1}$ for all $n$ and
   $\phi(X \setminus X_0) \subseteq X \setminus X_0$, degree-$0$ monomials built from a contractive
   approximate unit of $C_0(X \setminus X_0, \mathbb{C})$ form a contractive two-sided approximate
   unit of $\mathcal{I}$ (`hasContractiveApproximateUnit_of_forall_eq_succ_and_image_compl`). Under
   a proper continuous surjection $\phi$ and $\mathcal{I} \neq 0$, $\mathcal{I}$ has a bounded
   (or contractive) two-sided approximate unit if and only if $X_n = X_{n+1}$ for all $n$ and
   $\phi(X \setminus X_0) = X \setminus X_0$ (`hasBoundedApproximateUnit_iff`,
   `hasContractiveApproximateUnit_iff`).
2. **Automatic contractivity and global approximate unit**: On every associated ideal
   $\mathcal{I} \sim \{X_n\}_{n=0}^\infty$, bounded and contractive two-sided approximate units
   coincide (`hasContractiveApproximateUnit_iff_hasBoundedApproximateUnit`, assembled with the
   left and right counterparts in `associatedIdeal_contractive_iff_bounded`), and the full
   semicrossed product $C_0(X) \times_\phi \mathbb{Z}_+$ admits a contractive two-sided approximate
   unit (`hasContractiveApproximateUnit_semicrossedProduct`).
3. **Concrete infinite dynamical system witnesses**:
   - Discrete bilateral shift `intShiftHomeo : ℤ ≃ₜ ℤ` ($m \mapsto m + 1$):
     - Strictly decreasing ray sequence $X_n = (-\infty, -n] \cap \mathbb{Z}$ (`intNegRaySeq`,
       `intLeftOnlyIdeal`): nonzero proper ideal with a contractive left approximate unit and no
       bounded right approximate unit.
     - Constant ray sequence $X_n = [0, \infty) \cap \mathbb{Z}$ (`intNonnegConstSeq`,
       `intRightOnlyIdeal`): nonzero proper ideal with a contractive right approximate unit and no
       bounded left approximate unit.
   - Alexandroff compactification shift `onePointIntShiftHomeo : OnePoint ℤ ≃ₜ OnePoint ℤ` fixing
     $\infty$ with constant singleton sequence $X_n = \{\infty\}$ (`onePointInftyConstSeq`,
     `onePointC0Ideal`): infinite compact Hausdorff dynamical system whose nonzero proper ideal
     admits a contractive two-sided approximate unit.

## Main declarations (in `Papers.arxiv_2301_04380.SemicrossedProduct`)

- `hasContractiveApproximateUnit_of_forall_eq_succ_and_image_compl`
- `hasBoundedApproximateUnit_iff`
- `hasContractiveApproximateUnit_iff`
- `hasContractiveApproximateUnit_iff_hasBoundedApproximateUnit`
- `associatedIdeal_contractive_iff_bounded`
- `hasContractiveApproximateUnit_semicrossedProduct`
- `hasBoundedApproximateUnit_semicrossedProduct`
- `intShiftHomeo`, `intNegRaySeq`, `intLeftOnlyIdeal`
- `intNonnegConstSeq`, `intRightOnlyIdeal`
- `onePointIntShiftHomeo`, `onePointInftyConstSeq`
- `onePointC0Ideal`, `hasContractiveApproximateUnit_onePointC0Ideal`

## Source correspondence

- `main.tex` (`arXiv:2301.04380v1`), Section 2 (`lines 314–339`):
  -  (`lines 318–329`): `hasBoundedApproximateUnit_iff`,
    `hasContractiveApproximateUnit_iff`,
    `hasContractiveApproximateUnit_of_forall_eq_succ_and_image_compl`.
  - `lines 336–338` (automatic contractivity and contractive approximate unit on
    $C_0(X) \times_\phi \mathbb{Z}_+$):
    `hasContractiveApproximateUnit_iff_hasBoundedApproximateUnit`,
    `associatedIdeal_contractive_iff_bounded`,
    `hasContractiveApproximateUnit_semicrossedProduct`,
    `hasBoundedApproximateUnit_semicrossedProduct`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2301_04380

open Filter Set
open scoped Topology ZeroAtInfty OnePoint

universe u

namespace SemicrossedProduct

/-! ### 1. Two-sided approximate units in associated ideals -/

section TwoSidedApproximateUnit

variable {X : Type u} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] {φ : X → X}

private lemma exists_bump_for_left (hφ : IsProperMap φ) {X₀ : Set X} (hX₀ : IsClosed X₀)
    (h_im : ∀ n : ℕ, φ^[n] '' (Set.univ \ X₀) ⊆ Set.univ \ X₀)
    (l : ℕ) {g : C₀(X, ℂ)} (hg_van : ∀ x ∈ X₀, g x = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : C₀(X, ℂ), (∀ x : X, δ ≤ ‖g x‖ → w (φ^[l] x) = 1) ∧ ∀ x ∈ X₀, w x = 0 := by
  let D : Set X := {x : X | δ ≤ ‖g x‖}
  have hD_sub : D ⊆ Set.univ \ X₀ := fun x hx ↦ ⟨mem_univ x, fun hx0 ↦ by
    have hx' : δ ≤ ‖g x‖ := hx
    rw [hg_van x hx0, norm_zero] at hx'; exact not_lt_of_ge hx' hδ⟩
  have hK_comp : IsCompact (φ^[l] '' D) :=
    (isCompact_superlevel g hδ).image (isProperMap_iterate hφ l).continuous
  have hK_sub : φ^[l] '' D ⊆ X₀ᶜ := fun y hy ↦ (h_im l (image_mono hD_sub hy)).2
  obtain ⟨v, hvK, hv_supp, -⟩ :=
    ZeroAtInftyContinuousMap.exists_eqOn_one_of_isCompact_subset_isOpen
      hK_comp hX₀.isOpen_compl hK_sub
  refine ⟨ZeroAtInftyContinuousMap.ofRealLI X ℂ v,
    fun x hx ↦ by simp [hvK ⟨x, hx, rfl⟩], fun x hx0 ↦ ?_⟩
  have hvx : v x = 0 := Function.notMem_support.mp fun hs ↦ hv_supp hs hx0
  simp [hvx]

/-- If an associated ideal `I ~ {Xₙ}` satisfies `X_seq n = X_seq (n + 1)` for all `n : ℕ` and
`φ '' (Set.univ \ X_seq 0) ⊆ Set.univ \ X_seq 0`, then `I` admits a contractive two-sided
approximate unit `{U⁰ u_λ}` built from a contractive approximate unit of `C₀(X \ X_seq 0, ℂ)`. -/
theorem hasContractiveApproximateUnit_of_forall_eq_succ_and_image_compl (hφ : IsProperMap φ)
    {I : NonUnitalSubalgebra ℂ (SemicrossedProduct X φ hφ)} {X_seq : ℕ → Set X}
    (hI : IsAssociatedIdeal hφ I X_seq)
    (hconst : ∀ n : ℕ, X_seq n = X_seq (n + 1))
    (him : φ '' (Set.univ \ X_seq 0) ⊆ Set.univ \ X_seq 0) :
    NormedRing.HasContractiveApproximateUnit ↥I := by
  obtain ⟨hX, rfl⟩ := hI
  have hseq0 (n : ℕ) : X_seq n = X_seq 0 := by
    induction n with
    | zero => rfl
    | succ n ih => exact (hconst n).symm.trans ih
  have h_iter (n : ℕ) : φ^[n] '' (Set.univ \ X_seq 0) ⊆ Set.univ \ X_seq 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ, image_comp]; exact (image_mono him).trans ih
  obtain ⟨Λ, hne, hpre, hdir, u, hu_van, hu_norm, hu_approx⟩ :=
    ZeroAtInftyContinuousMap.exists_net_contractiveApproximateUnit_vanishing (hX.isClosed 0)
  let _ : Nonempty Λ := hne
  let _ : Preorder Λ := hpre
  let _ : IsDirected Λ (· ≤ ·) := hdir
  let U₀ : Λ → ↥(idealOfSetSeq hφ hX) := fun i ↦
    ⟨monomial hφ 0 (u i), (monomial_mem_idealOfSetSeq_iff hφ hX 0 (u i)).mpr (hu_van i)⟩
  refine NormedRing.HasContractiveApproximateUnit.of_net U₀
    (fun i ↦ by change ‖monomial hφ 0 (u i)‖ ≤ 1; rw [norm_monomial]; exact hu_norm i)
    (fun A ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_)
    (fun A ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_)
  · obtain ⟨k, hk⟩ :=
      (Metric.tendsto_nhds.mp (tendsto_cesaroMean hφ A.1) (ε / 4) (by linarith)).exists
    have hAC : ‖A.1 - cesaroMean hφ k A.1‖ < ε / 4 := by
      simpa only [dist_comm, dist_eq_norm] using hk
    let M_norm : ℝ := max ‖A.1‖ 1
    have hM_pos : 0 < M_norm := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let δ : ℝ := ε / (4 * ((k : ℝ) + 1))
    have hδ : 0 < δ := by positivity
    let g : ℕ → C₀(X, ℂ) := fun l ↦ fourierCoeff hφ l (cesaroMean hφ k A.1)
    have hg_mem : cesaroMean hφ k A.1 ∈ idealOfSetSeq hφ hX :=
      cesaroMean_mem_idealOfSetSeq hφ hX A.2 k
    have hg_van0 (l : ℕ) : ∀ x ∈ X_seq 0, g l x = 0 := fun x hx ↦
      (mem_idealOfSetSeq_iff hφ hX _).mp hg_mem l x (hseq0 l ▸ hx)
    choose w hw_one hw_van using fun l : ℕ ↦
      exists_bump_for_left hφ (hX.isClosed 0) h_iter l (hg_van0 l) hδ
    have hev : ∀ᶠ i in atTop, ∀ l ∈ Finset.range (k + 1), ‖u i * w l - w l‖ < δ / M_norm := by
      rw [eventually_all_finset]; intro l _
      simpa only [dist_eq_norm] using
        Metric.tendsto_nhds.mp (hu_approx (w l) (hw_van l)).1 (δ / M_norm) (by positivity)
    refine hev.mono fun i hi ↦ ?_
    rw [Subtype.dist_eq, dist_eq_norm]
    have hsum_eq : monomial hφ 0 (u i) * cesaroMean hφ k A.1 - cesaroMean hφ k A.1 =
        ∑ l ∈ Finset.range (k + 1), monomial hφ l (shiftEndo hφ l (u i) * g l - g l) := by
      nth_rw 1 [cesaroMean_eq_sum_monomial hφ k A.1]
      nth_rw 2 [cesaroMean_eq_sum_monomial hφ k A.1]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [monomial_mul_monomial, zero_add, ← monomial_sub]
    have hmid : ‖monomial hφ 0 (u i) * cesaroMean hφ k A.1 - cesaroMean hφ k A.1‖ ≤ ε / 2 := by
      rw [hsum_eq]
      calc ‖∑ l ∈ Finset.range (k + 1), monomial hφ l (shiftEndo hφ l (u i) * g l - g l)‖
          ≤ ∑ l ∈ Finset.range (k + 1), ‖shiftEndo hφ l (u i) * g l - g l‖ := by
            simpa only [norm_monomial] using norm_sum_le (Finset.range (k + 1)) fun l ↦
              monomial hφ l (shiftEndo hφ l (u i) * g l - g l)
        _ ≤ ∑ _l ∈ Finset.range (k + 1), 2 * δ := Finset.sum_le_sum fun l hl ↦
            norm_shiftEndo_mul_sub_le hφ l (hu_norm i) hM_pos
              ((norm_fourierCoeff_le hφ l _).trans
                ((norm_cesaroMean_le hφ k A.1).trans (le_max_left _ _)))
              hδ (hw_one l) (hi l hl)
        _ = ε / 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; dsimp only [δ]
            have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
            push_cast; field_simp [hk1]; ring
    have hleft : ‖monomial hφ 0 (u i) * (A.1 - cesaroMean hφ k A.1)‖ < ε / 4 :=
      (norm_mul_le _ _).trans_lt <| (mul_le_mul_of_nonneg_right
        ((norm_monomial hφ 0 (u i)).trans_le (hu_norm i)) (norm_nonneg _)).trans_lt
        (by simpa only [one_mul] using hAC)
    calc ‖(U₀ i * A).1 - A.1‖
        = ‖monomial hφ 0 (u i) * (A.1 - cesaroMean hφ k A.1) +
            (monomial hφ 0 (u i) * cesaroMean hφ k A.1 - cesaroMean hφ k A.1) +
            (cesaroMean hφ k A.1 - A.1)‖ := by
          change ‖monomial hφ 0 (u i) * A.1 - A.1‖ = _; congr 1; noncomm_ring
      _ ≤ ‖monomial hφ 0 (u i) * (A.1 - cesaroMean hφ k A.1)‖ +
            ‖monomial hφ 0 (u i) * cesaroMean hφ k A.1 - cesaroMean hφ k A.1‖ +
            ‖A.1 - cesaroMean hφ k A.1‖ := by
          grw [norm_add_le, norm_add_le, norm_sub_rev (cesaroMean hφ k A.1) A.1]
      _ < ε / 4 + ε / 2 + ε / 4 := by linarith
      _ = ε := by ring
  · obtain ⟨k, hk⟩ :=
      (Metric.tendsto_nhds.mp (tendsto_cesaroMean hφ A.1) (ε / 4) (by linarith)).exists
    have hAC : ‖A.1 - cesaroMean hφ k A.1‖ < ε / 4 := by
      simpa only [dist_comm, dist_eq_norm] using hk
    let Abar : SemicrossedProduct X φ hφ := cesaroMean hφ k A.1
    have hAbar_mem : Abar ∈ idealOfSetSeq hφ hX := cesaroMean_mem_idealOfSetSeq hφ hX A.2 k
    let g : ℕ → C₀(X, ℂ) := fun l ↦ fourierCoeff hφ l Abar
    have hg_van0 (l : ℕ) : ∀ x ∈ X_seq 0, g l x = 0 := fun x hx ↦
      (mem_idealOfSetSeq_iff hφ hX Abar).mp hAbar_mem l x (hseq0 l ▸ hx)
    have hev : ∀ᶠ i in atTop,
        ∀ l ∈ Finset.range (k + 1), ‖g l * u i - g l‖ < ε / (2 * ((k : ℝ) + 1)) := by
      rw [eventually_all_finset]; intro l _
      simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp (hu_approx (g l) (hg_van0 l)).2
        (ε / (2 * ((k : ℝ) + 1))) (div_pos hε (by positivity))
    refine hev.mono fun i hi ↦ ?_
    rw [Subtype.dist_eq, dist_eq_norm]
    have hsum_eq : Abar * monomial hφ 0 (u i) - Abar =
        ∑ l ∈ Finset.range (k + 1), monomial hφ l (g l * u i - g l) := by
      have hexp : Abar = ∑ l ∈ Finset.range (k + 1), monomial hφ l (g l) :=
        cesaroMean_eq_sum_monomial hφ k A.1
      conv_lhs => rw [hexp]
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by
        rw [monomial_mul_monomial, add_zero, shiftEndo_zero, monomial_sub]
    have hmid : ‖Abar * monomial hφ 0 (u i) - Abar‖ < ε / 2 := by
      rw [hsum_eq]
      calc ‖∑ l ∈ Finset.range (k + 1), monomial hφ l (g l * u i - g l)‖
          ≤ ∑ l ∈ Finset.range (k + 1), ‖g l * u i - g l‖ := by
            simpa only [norm_monomial] using
              norm_sum_le (Finset.range (k + 1)) fun l ↦ monomial hφ l (g l * u i - g l)
        _ < ∑ _l ∈ Finset.range (k + 1), ε / (2 * ((k : ℝ) + 1)) :=
            Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩ hi
        _ = ε / 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
            push_cast; field_simp [hk1]
    have hleft : ‖(A.1 - Abar) * monomial hφ 0 (u i)‖ < ε / 4 :=
      (norm_mul_le _ _).trans_lt <| (mul_le_mul_of_nonneg_left
        ((norm_monomial hφ 0 (u i)).trans_le (hu_norm i)) (norm_nonneg _)).trans_lt
        (by simpa only [mul_one] using hAC)
    calc ‖(A * U₀ i).1 - A.1‖
        = ‖(A.1 - Abar) * monomial hφ 0 (u i) +
            (Abar * monomial hφ 0 (u i) - Abar) + (Abar - A.1)‖ := by
          change ‖A.1 * monomial hφ 0 (u i) - A.1‖ = _; rw [sub_mul]; congr 1; abel
      _ ≤ ‖(A.1 - Abar) * monomial hφ 0 (u i)‖ +
            ‖Abar * monomial hφ 0 (u i) - Abar‖ + ‖A.1 - Abar‖ := by
          grw [norm_add_le, norm_add_le, norm_sub_rev Abar A.1]
      _ < ε / 4 + ε / 2 + ε / 4 := by linarith
      _ = ε := by ring

/-- A nonzero associated ideal `I ~ {Xₙ}` under a proper continuous surjection `φ` admits a bounded
two-sided approximate unit if and only if `X_seq n = X_seq (n + 1)` for all `n : ℕ` and
`φ '' (Set.univ \ X_seq 0) = Set.univ \ X_seq 0`. -/
theorem hasBoundedApproximateUnit_iff (hφ : IsProperMap φ) (hφ_surj : Function.Surjective φ)
    {I : NonUnitalSubalgebra ℂ (SemicrossedProduct X φ hφ)} {X_seq : ℕ → Set X}
    (hI : IsAssociatedIdeal hφ I X_seq) (hI_ne : I ≠ ⊥) :
    NormedRing.HasBoundedApproximateUnit ↥I ↔
      (∀ n : ℕ, X_seq n = X_seq (n + 1)) ∧
        φ '' (Set.univ \ X_seq 0) = Set.univ \ X_seq 0 := by
  constructor
  · intro h
    have hconst : ∀ n : ℕ, X_seq n = X_seq (n + 1) :=
      forall_eq_succ_of_hasBoundedRightApproximateUnit hφ hI h.hasBoundedRightApproximateUnit
    obtain ⟨-, h_iter⟩ :=
      (hasBoundedLeftApproximateUnit_iff_iterate_image_compl hφ hφ_surj hI hI_ne).mp
        h.hasBoundedLeftApproximateUnit
    refine ⟨hconst, ?_⟩
    have h1 := h_iter 1
    rwa [Function.iterate_one, ← hconst 0] at h1
  · rintro ⟨hconst, him⟩
    exact (hasContractiveApproximateUnit_of_forall_eq_succ_and_image_compl
      hφ hI hconst him.subset).hasBoundedApproximateUnit

/-- A nonzero associated ideal `I ~ {Xₙ}` under a proper continuous surjection `φ` admits a
contractive two-sided approximate unit if and only if `X_seq n = X_seq (n + 1)` for all `n : ℕ` and
`φ '' (Set.univ \ X_seq 0) = Set.univ \ X_seq 0`. -/
theorem hasContractiveApproximateUnit_iff (hφ : IsProperMap φ) (hφ_surj : Function.Surjective φ)
    {I : NonUnitalSubalgebra ℂ (SemicrossedProduct X φ hφ)} {X_seq : ℕ → Set X}
    (hI : IsAssociatedIdeal hφ I X_seq) (hI_ne : I ≠ ⊥) :
    NormedRing.HasContractiveApproximateUnit ↥I ↔
      (∀ n : ℕ, X_seq n = X_seq (n + 1)) ∧
        φ '' (Set.univ \ X_seq 0) = Set.univ \ X_seq 0 :=
  ⟨fun h ↦ (hasBoundedApproximateUnit_iff hφ hφ_surj hI hI_ne).mp h.hasBoundedApproximateUnit,
    fun ⟨hconst, him⟩ ↦
      hasContractiveApproximateUnit_of_forall_eq_succ_and_image_compl hφ hI hconst him.subset⟩

/-! ### 2. Automatic contractivity and global approximate unit -/

/-- For every associated ideal `I ~ {Xₙ}` of `SemicrossedProduct X φ hφ`, having a contractive
two-sided approximate unit is equivalent to having a bounded two-sided approximate unit. -/
theorem hasContractiveApproximateUnit_iff_hasBoundedApproximateUnit (hφ : IsProperMap φ)
    {I : NonUnitalSubalgebra ℂ (SemicrossedProduct X φ hφ)} {X_seq : ℕ → Set X}
    (hI : IsAssociatedIdeal hφ I X_seq) :
    NormedRing.HasContractiveApproximateUnit ↥I ↔
      NormedRing.HasBoundedApproximateUnit ↥I := by
  refine ⟨NormedRing.HasContractiveApproximateUnit.hasBoundedApproximateUnit, fun h ↦ ?_⟩
  have hconst : ∀ n : ℕ, X_seq n = X_seq (n + 1) :=
    forall_eq_succ_of_hasBoundedRightApproximateUnit hφ hI h.hasBoundedRightApproximateUnit
  have h1 :=
    iterate_image_compl_subset_of_hasBoundedLeftApproximateUnit hφ hI
      h.hasBoundedLeftApproximateUnit 1
  rw [Function.iterate_one, ← hconst 0] at h1
  exact hasContractiveApproximateUnit_of_forall_eq_succ_and_image_compl hφ hI hconst h1

/-- Combined automatic contractivity for left, right, and two-sided approximate units on any
associated ideal `I ~ {Xₙ}` of `SemicrossedProduct X φ hφ`. -/
theorem associatedIdeal_contractive_iff_bounded (hφ : IsProperMap φ)
    {I : NonUnitalSubalgebra ℂ (SemicrossedProduct X φ hφ)} {X_seq : ℕ → Set X}
    (hI : IsAssociatedIdeal hφ I X_seq) :
    (NormedRing.HasContractiveLeftApproximateUnit ↥I ↔
        NormedRing.HasBoundedLeftApproximateUnit ↥I) ∧
      (NormedRing.HasContractiveRightApproximateUnit ↥I ↔
        NormedRing.HasBoundedRightApproximateUnit ↥I) ∧
      (NormedRing.HasContractiveApproximateUnit ↥I ↔
        NormedRing.HasBoundedApproximateUnit ↥I) :=
  ⟨hasContractiveLeftApproximateUnit_iff_hasBoundedLeftApproximateUnit hφ hI,
    hasContractiveRightApproximateUnit_iff_hasBoundedRightApproximateUnit hφ hI,
    hasContractiveApproximateUnit_iff_hasBoundedApproximateUnit hφ hI⟩

/-- For any locally compact Hausdorff space `X` and proper map `φ : X → X`, the semicrossed product
`SemicrossedProduct X φ hφ` admits a contractive two-sided approximate unit. -/
theorem hasContractiveApproximateUnit_semicrossedProduct (hφ : IsProperMap φ) :
    NormedRing.HasContractiveApproximateUnit (SemicrossedProduct X φ hφ) := by
  have hX_empty : IsAdmissibleSetSeq φ (fun _ : ℕ ↦ (∅ : Set X)) :=
    ⟨fun _ ↦ isClosed_empty, fun _ ↦ by simp⟩
  have htop : idealOfSetSeq hφ hX_empty = ⊤ := by
    ext A; simp [mem_idealOfSetSeq_iff]
  have hI_top : IsAssociatedIdeal hφ ⊤ (fun _ : ℕ ↦ (∅ : Set X)) := ⟨hX_empty, htop.symm⟩
  have hcau_top :
      NormedRing.HasContractiveApproximateUnit
        ↥(⊤ : NonUnitalSubalgebra ℂ (SemicrossedProduct X φ hφ)) :=
    hasContractiveApproximateUnit_of_forall_eq_succ_and_image_compl
      hφ hI_top (fun _ ↦ rfl) (by simp)
  let topLIE :
      ↥(⊤ : NonUnitalSubalgebra ℂ (SemicrossedProduct X φ hφ)) ≃ₗᵢ[ℂ]
        SemicrossedProduct X φ hφ :=
    { toFun := Subtype.val
      invFun := fun A ↦ ⟨A, trivial⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun _ ↦ rfl }
  exact (LinearIsometryEquiv.hasContractiveApproximateUnit_iff topLIE (fun _ _ ↦ rfl)).mp hcau_top

/-- For any locally compact Hausdorff space `X` and proper map `φ : X → X`, the semicrossed product
`SemicrossedProduct X φ hφ` admits a bounded two-sided approximate unit. -/
theorem hasBoundedApproximateUnit_semicrossedProduct (hφ : IsProperMap φ) :
    NormedRing.HasBoundedApproximateUnit (SemicrossedProduct X φ hφ) :=
  (hasContractiveApproximateUnit_semicrossedProduct hφ).hasBoundedApproximateUnit

end TwoSidedApproximateUnit

/-! ### 3. Concrete infinite dynamical system witnesses -/

section DiscreteIntShiftWitnesses

/-- The bilateral unit shift homeomorphism `m ↦ m + 1` on `ℤ` with the discrete topology. -/
@[expose] def intShiftHomeo : ℤ ≃ₜ ℤ where
  toFun m := m + 1
  invFun m := m - 1
  left_inv m := add_sub_cancel_right m 1
  right_inv m := sub_add_cancel m 1
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

@[simp, grind =] theorem intShiftHomeo_apply (m : ℤ) : intShiftHomeo m = m + 1 := rfl
@[simp, grind =] theorem intShiftHomeo_symm_apply (m : ℤ) : intShiftHomeo.symm m = m - 1 := rfl

private lemma intShiftHomeo_iterate_apply (n : ℕ) (m : ℤ) :
    (⇑intShiftHomeo)^[n] m = m + (n : ℤ) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply, intShiftHomeo_apply, ih]; omega

/-- Strictly decreasing ray sequence `Xₙ = {m : ℤ | m ≤ -n}` for `intShiftHomeo`. -/
def intNegRaySeq (n : ℕ) : Set ℤ := {m : ℤ | m ≤ -(n : ℤ)}

@[simp, grind =] theorem mem_intNegRaySeq_iff (n : ℕ) (m : ℤ) :
    m ∈ intNegRaySeq n ↔ m ≤ -(n : ℤ) := Iff.rfl

/-- `intNegRaySeq` is an admissible closed set sequence for `intShiftHomeo`. -/
theorem isAdmissibleSetSeq_intNegRaySeq : IsAdmissibleSetSeq ⇑intShiftHomeo intNegRaySeq := by
  refine ⟨fun _ ↦ isClosed_discrete _, fun n m hm ↦ ?_⟩
  rcases hm with hm | ⟨k, hk, rfl⟩ <;>
    simp only [mem_intNegRaySeq_iff, intShiftHomeo_apply] at * <;> omega

/-- Strict descent `intNegRaySeq (n + 1) ⊂ intNegRaySeq n` for every `n : ℕ`. -/
theorem intNegRaySeq_ssubset_pred (n : ℕ) : intNegRaySeq (n + 1) ⊂ intNegRaySeq n := by
  refine ssubset_of_subset_not_subset (isAdmissibleSetSeq_intNegRaySeq.subset_pred n) fun hsub ↦ ?_
  have hmem : -(n : ℤ) ∈ intNegRaySeq (n + 1) := hsub (by simp)
  simp only [mem_intNegRaySeq_iff] at hmem
  omega

/-- Associated ideal of `SemicrossedProduct ℤ ⇑intShiftHomeo _` having a contractive left
approximate unit and no bounded right approximate unit. -/
def intLeftOnlyIdeal :
    NonUnitalSubalgebra ℂ (SemicrossedProduct ℤ ⇑intShiftHomeo intShiftHomeo.isProperMap) :=
  idealOfSetSeq intShiftHomeo.isProperMap isAdmissibleSetSeq_intNegRaySeq

/-- `intLeftOnlyIdeal` is associated to `intNegRaySeq`. -/
theorem isAssociatedIdeal_intLeftOnlyIdeal :
    IsAssociatedIdeal intShiftHomeo.isProperMap intLeftOnlyIdeal intNegRaySeq :=
  ⟨isAdmissibleSetSeq_intNegRaySeq, rfl⟩

/-- `intLeftOnlyIdeal` is nonzero. -/
theorem intLeftOnlyIdeal_ne_bot : intLeftOnlyIdeal ≠ ⊥ := by
  rw [ne_bot_iff_of_isAssociatedIdeal intShiftHomeo.isProperMap isAssociatedIdeal_intLeftOnlyIdeal]
  refine ⟨0, fun h ↦ ?_⟩
  have h1 : (1 : ℤ) ∈ intNegRaySeq 0 := h ▸ mem_univ 1
  simp at h1

/-- `intLeftOnlyIdeal` is a proper ideal. -/
theorem intLeftOnlyIdeal_ne_top : intLeftOnlyIdeal ≠ ⊤ := by
  intro htop
  obtain ⟨f, hf0, -, -⟩ :=
    exists_zeroAtInfty_apply_eq_one_eqOn_zero (isClosed_empty : IsClosed (∅ : Set ℤ))
      (notMem_empty (0 : ℤ))
  have hmem : monomial intShiftHomeo.isProperMap 0 f ∈ intLeftOnlyIdeal := htop ▸ trivial
  have h0 : f 0 = 0 :=
    (monomial_mem_idealOfSetSeq_iff intShiftHomeo.isProperMap isAdmissibleSetSeq_intNegRaySeq
      0 f).mp hmem 0 (by simp)
  exact one_ne_zero (hf0.symm.trans h0)

/-- `intLeftOnlyIdeal` admits a contractive left approximate unit. -/
theorem hasContractiveLeftApproximateUnit_intLeftOnlyIdeal :
    NormedRing.HasContractiveLeftApproximateUnit ↥intLeftOnlyIdeal := by
  refine hasContractiveLeftApproximateUnit_of_iterate_image_compl
    intShiftHomeo.isProperMap isAssociatedIdeal_intLeftOnlyIdeal fun n ↦ ?_
  rintro _ ⟨m, ⟨-, hmn⟩, rfl⟩
  simp only [mem_intNegRaySeq_iff] at hmn
  refine ⟨mem_univ _, ?_⟩
  rw [intShiftHomeo_iterate_apply, mem_intNegRaySeq_iff]
  omega

/-- `intLeftOnlyIdeal` admits a bounded left approximate unit. -/
theorem hasBoundedLeftApproximateUnit_intLeftOnlyIdeal :
    NormedRing.HasBoundedLeftApproximateUnit ↥intLeftOnlyIdeal :=
  hasContractiveLeftApproximateUnit_intLeftOnlyIdeal.hasBoundedLeftApproximateUnit

/-- `intLeftOnlyIdeal` admits no bounded right approximate unit. -/
theorem not_hasBoundedRightApproximateUnit_intLeftOnlyIdeal :
    ¬ NormedRing.HasBoundedRightApproximateUnit ↥intLeftOnlyIdeal := fun h ↦
  (intNegRaySeq_ssubset_pred 0).ne.symm
    (forall_eq_succ_of_hasBoundedRightApproximateUnit
      intShiftHomeo.isProperMap isAssociatedIdeal_intLeftOnlyIdeal h 0)

/-- Constant non-negative ray sequence `Xₙ = {m : ℤ | 0 ≤ m}` for `intShiftHomeo`. -/
def intNonnegConstSeq (_n : ℕ) : Set ℤ := {m : ℤ | 0 ≤ m}

@[simp, grind =] theorem mem_intNonnegConstSeq_iff (n : ℕ) (m : ℤ) :
    m ∈ intNonnegConstSeq n ↔ 0 ≤ m := Iff.rfl

/-- `intNonnegConstSeq` is an admissible closed set sequence for `intShiftHomeo`. -/
theorem isAdmissibleSetSeq_intNonnegConstSeq :
    IsAdmissibleSetSeq ⇑intShiftHomeo intNonnegConstSeq := by
  refine ⟨fun _ ↦ isClosed_discrete _, fun n m hm ↦ ?_⟩
  rcases hm with hm | ⟨k, hk, rfl⟩ <;>
    simp only [mem_intNonnegConstSeq_iff, intShiftHomeo_apply] at * <;> omega

/-- Associated ideal of `SemicrossedProduct ℤ ⇑intShiftHomeo _` having a contractive right
approximate unit and no bounded left approximate unit. -/
def intRightOnlyIdeal :
    NonUnitalSubalgebra ℂ (SemicrossedProduct ℤ ⇑intShiftHomeo intShiftHomeo.isProperMap) :=
  idealOfSetSeq intShiftHomeo.isProperMap isAdmissibleSetSeq_intNonnegConstSeq

/-- `intRightOnlyIdeal` is associated to `intNonnegConstSeq`. -/
theorem isAssociatedIdeal_intRightOnlyIdeal :
    IsAssociatedIdeal intShiftHomeo.isProperMap intRightOnlyIdeal intNonnegConstSeq :=
  ⟨isAdmissibleSetSeq_intNonnegConstSeq, rfl⟩

/-- `intRightOnlyIdeal` is nonzero. -/
theorem intRightOnlyIdeal_ne_bot : intRightOnlyIdeal ≠ ⊥ := by
  rw [ne_bot_iff_of_isAssociatedIdeal intShiftHomeo.isProperMap isAssociatedIdeal_intRightOnlyIdeal]
  refine ⟨0, fun h ↦ ?_⟩
  have h1 : (-1 : ℤ) ∈ intNonnegConstSeq 0 := h ▸ mem_univ (-1)
  simp at h1

/-- `intRightOnlyIdeal` is a proper ideal. -/
theorem intRightOnlyIdeal_ne_top : intRightOnlyIdeal ≠ ⊤ := by
  intro htop
  obtain ⟨f, hf0, -, -⟩ :=
    exists_zeroAtInfty_apply_eq_one_eqOn_zero (isClosed_empty : IsClosed (∅ : Set ℤ))
      (notMem_empty (0 : ℤ))
  have hmem : monomial intShiftHomeo.isProperMap 0 f ∈ intRightOnlyIdeal := htop ▸ trivial
  have h0 : f 0 = 0 :=
    (monomial_mem_idealOfSetSeq_iff intShiftHomeo.isProperMap isAdmissibleSetSeq_intNonnegConstSeq
      0 f).mp hmem 0 (by simp)
  exact one_ne_zero (hf0.symm.trans h0)

/-- `intRightOnlyIdeal` admits a contractive right approximate unit. -/
theorem hasContractiveRightApproximateUnit_intRightOnlyIdeal :
    NormedRing.HasContractiveRightApproximateUnit ↥intRightOnlyIdeal :=
  hasContractiveRightApproximateUnit_of_forall_eq_succ
    intShiftHomeo.isProperMap isAssociatedIdeal_intRightOnlyIdeal (fun _ ↦ rfl)

/-- `intRightOnlyIdeal` admits a bounded right approximate unit. -/
theorem hasBoundedRightApproximateUnit_intRightOnlyIdeal :
    NormedRing.HasBoundedRightApproximateUnit ↥intRightOnlyIdeal :=
  hasContractiveRightApproximateUnit_intRightOnlyIdeal.hasBoundedRightApproximateUnit

/-- `intRightOnlyIdeal` admits no bounded left approximate unit. -/
theorem not_hasBoundedLeftApproximateUnit_intRightOnlyIdeal :
    ¬ NormedRing.HasBoundedLeftApproximateUnit ↥intRightOnlyIdeal := by
  intro h
  have hsub := iterate_image_compl_subset_of_hasBoundedLeftApproximateUnit
    intShiftHomeo.isProperMap isAssociatedIdeal_intRightOnlyIdeal h 1
  have hmem : intShiftHomeo (-1) ∈ Set.univ \ intNonnegConstSeq 0 :=
    hsub ⟨-1, ⟨mem_univ _, by simp⟩, rfl⟩
  exact hmem.2 (by simp)

end DiscreteIntShiftWitnesses

section OnePointIntShiftWitness

/-- Extension of the bilateral integer shift `intShiftHomeo` to a homeomorphism of the one-point
compactification `OnePoint ℤ` fixing `∞`. -/
@[expose] def onePointIntShiftHomeo : OnePoint ℤ ≃ₜ OnePoint ℤ :=
  intShiftHomeo.onePointCongr

@[simp, grind =] theorem onePointIntShiftHomeo_infty :
    onePointIntShiftHomeo (∞ : OnePoint ℤ) = ∞ := rfl

@[simp, grind =] theorem onePointIntShiftHomeo_coe (m : ℤ) :
    onePointIntShiftHomeo (m : OnePoint ℤ) = ((m + 1 : ℤ) : OnePoint ℤ) := rfl

@[simp, grind =] theorem onePointIntShiftHomeo_symm_infty :
    onePointIntShiftHomeo.symm (∞ : OnePoint ℤ) = ∞ := rfl

@[simp, grind =] theorem onePointIntShiftHomeo_symm_coe (m : ℤ) :
    onePointIntShiftHomeo.symm (m : OnePoint ℤ) = ((m - 1 : ℤ) : OnePoint ℤ) := rfl

/-- Constant singleton sequence `Xₙ = {∞}` on `OnePoint ℤ`. -/
@[expose] def onePointInftyConstSeq (_n : ℕ) : Set (OnePoint ℤ) := {(∞ : OnePoint ℤ)}

@[simp, grind =] theorem onePointInftyConstSeq_apply (n : ℕ) :
    onePointInftyConstSeq n = {(∞ : OnePoint ℤ)} := rfl

/-- `onePointInftyConstSeq` is an admissible closed set sequence for `onePointIntShiftHomeo`. -/
theorem isAdmissibleSetSeq_onePointInftyConstSeq :
    IsAdmissibleSetSeq ⇑onePointIntShiftHomeo onePointInftyConstSeq :=
  ⟨fun _ ↦ OnePoint.isClosed_infty, fun _ ↦ by simp⟩

/-- The ideal of elements in `SemicrossedProduct (OnePoint ℤ) ⇑onePointIntShiftHomeo _` whose
Fourier coefficients vanish at `∞`. -/
def onePointC0Ideal :
    NonUnitalSubalgebra ℂ
      (SemicrossedProduct (OnePoint ℤ) ⇑onePointIntShiftHomeo
        onePointIntShiftHomeo.isProperMap) :=
  idealOfSetSeq onePointIntShiftHomeo.isProperMap isAdmissibleSetSeq_onePointInftyConstSeq

/-- `onePointC0Ideal` is associated to `onePointInftyConstSeq`. -/
theorem isAssociatedIdeal_onePointC0Ideal :
    IsAssociatedIdeal onePointIntShiftHomeo.isProperMap onePointC0Ideal onePointInftyConstSeq :=
  ⟨isAdmissibleSetSeq_onePointInftyConstSeq, rfl⟩

/-- `onePointC0Ideal` is nonzero. -/
theorem onePointC0Ideal_ne_bot : onePointC0Ideal ≠ ⊥ := by
  rw [ne_bot_iff_of_isAssociatedIdeal onePointIntShiftHomeo.isProperMap
    isAssociatedIdeal_onePointC0Ideal]
  refine ⟨0, fun h ↦ ?_⟩
  have h0 : ((0 : ℤ) : OnePoint ℤ) ∈ onePointInftyConstSeq 0 := h ▸ mem_univ _
  simp at h0

/-- `onePointC0Ideal` is a proper ideal of the unital semicrossed product on `OnePoint ℤ`. -/
theorem onePointC0Ideal_ne_top : onePointC0Ideal ≠ ⊤ := by
  intro htop
  have hmem : monomial onePointIntShiftHomeo.isProperMap 0 constOne ∈ onePointC0Ideal :=
    htop ▸ trivial
  have h0 : (constOne : C₀(OnePoint ℤ, ℂ)) (∞ : OnePoint ℤ) = 0 :=
    (monomial_mem_idealOfSetSeq_iff onePointIntShiftHomeo.isProperMap
      isAdmissibleSetSeq_onePointInftyConstSeq 0 constOne).mp hmem ∞ (by simp)
  rw [constOne_apply] at h0
  exact one_ne_zero h0

/-- Invariance of `(OnePoint ℤ) \ {∞}` under `onePointIntShiftHomeo`. -/
theorem image_compl_onePointInftyConstSeq :
    ⇑onePointIntShiftHomeo '' (Set.univ \ onePointInftyConstSeq 0) =
      Set.univ \ onePointInftyConstSeq 0 := by
  ext y
  simp only [onePointInftyConstSeq_apply, mem_image, Set.mem_sdiff, mem_univ, mem_singleton_iff,
    true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩
    intro hy
    apply hx
    exact onePointIntShiftHomeo.injective (hy.trans onePointIntShiftHomeo_infty.symm)
  · intro hy
    refine ⟨onePointIntShiftHomeo.symm y, fun hx ↦ hy ?_,
      onePointIntShiftHomeo.apply_symm_apply y⟩
    have h := congrArg onePointIntShiftHomeo hx
    rwa [onePointIntShiftHomeo.apply_symm_apply, onePointIntShiftHomeo_infty] at h

/-- `onePointC0Ideal` admits a contractive two-sided approximate unit on the infinite compact
Hausdorff space `OnePoint ℤ`. -/
theorem hasContractiveApproximateUnit_onePointC0Ideal :
    NormedRing.HasContractiveApproximateUnit ↥onePointC0Ideal :=
  hasContractiveApproximateUnit_of_forall_eq_succ_and_image_compl
    onePointIntShiftHomeo.isProperMap isAssociatedIdeal_onePointC0Ideal
    (fun _ ↦ rfl) image_compl_onePointInftyConstSeq.subset

/-- `onePointC0Ideal` admits a bounded two-sided approximate unit. -/
theorem hasBoundedApproximateUnit_onePointC0Ideal :
    NormedRing.HasBoundedApproximateUnit ↥onePointC0Ideal :=
  hasContractiveApproximateUnit_onePointC0Ideal.hasBoundedApproximateUnit

/-- Combined non-vacuity witness on the infinite compact Hausdorff dynamical system
`(OnePoint ℤ, onePointIntShiftHomeo)`. -/
theorem onePointC0Ideal_witness :
    Infinite (OnePoint ℤ) ∧
      onePointC0Ideal ≠ ⊥ ∧
      onePointC0Ideal ≠ ⊤ ∧
      (∀ n : ℕ, onePointInftyConstSeq n = onePointInftyConstSeq (n + 1)) ∧
      ⇑onePointIntShiftHomeo '' (Set.univ \ onePointInftyConstSeq 0) =
        Set.univ \ onePointInftyConstSeq 0 ∧
      NormedRing.HasContractiveApproximateUnit ↥onePointC0Ideal ∧
      NormedRing.HasBoundedApproximateUnit ↥onePointC0Ideal :=
  ⟨inferInstance, onePointC0Ideal_ne_bot, onePointC0Ideal_ne_top, fun _ ↦ rfl,
    image_compl_onePointInftyConstSeq, hasContractiveApproximateUnit_onePointC0Ideal,
    hasBoundedApproximateUnit_onePointC0Ideal⟩

end OnePointIntShiftWitness

end SemicrossedProduct

end Papers.arxiv_2301_04380
