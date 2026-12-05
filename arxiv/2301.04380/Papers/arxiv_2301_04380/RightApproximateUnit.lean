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

public import PaperLib.Analysis.BanachAlgebra.ApproximateUnit
public import Papers.arxiv_2301_04380.FourierAndIdeals

/-!
# Right Approximate Units in Associated Ideals of Semicrossed Products

Characterization of associated ideals $\mathcal{I} \sim \{X_n\}_{n=0}^\infty$ of
$C_0(X) \times_\phi \mathbb{Z}_+$ admitting a bounded or contractive right approximate unit,
in Lean with standard axioms:
1. Forward direction (`forall_eq_succ_of_hasBoundedRightApproximateUnit`): if
   $\mathcal{I} \sim \{X_n\}$ has a bounded right approximate unit, then $X_n = X_{n+1}$ for all
   $n \in \mathbb{Z}_+$.
2. Reverse direction (`hasContractiveRightApproximateUnit_of_forall_eq_succ`): if $X_n = X_{n+1}$
   for all $n \in \mathbb{Z}_+$, then $\{U^0 u_\lambda\}$ built from a contractive approximate
   unit $\{u_\lambda\}$ of $C_0(X \setminus X_0)$ is a contractive right approximate unit of
   $\mathcal{I}$.
3. Combined equivalences (`hasBoundedRightApproximateUnit_iff_forall_eq_succ`,
   `hasContractiveRightApproximateUnit_iff_forall_eq_succ`,
   `hasContractiveRightApproximateUnit_iff_hasBoundedRightApproximateUnit`).

## Main declarations (in `Papers.arxiv_2301_04380.SemicrossedProduct`)
- `forall_eq_succ_of_hasBoundedRightApproximateUnit`
- `hasContractiveRightApproximateUnit_of_forall_eq_succ`
- `hasBoundedRightApproximateUnit_iff_forall_eq_succ`
- `hasContractiveRightApproximateUnit_iff_forall_eq_succ`
- `hasContractiveRightApproximateUnit_iff_hasBoundedRightApproximateUnit`

## Source correspondence
`main.tex` (`arXiv:2301.04380v1`), Section 2 (`lines 86–132`):
 (`lines 94–132`) and the right-approximate-unit half of the bounded-vs-contractive
equivalence (`lines 73–80`, `253–383`). The Lean statements strictly generalize  by
omitting the unused surjectivity assumption on $\phi$ and the non-triviality assumption
$\mathcal{I} \neq 0$ (when $\mathcal{I} = 0$, $X_n = X$ for all $n$ and $0$ is a contractive
right approximate unit).

## Formalization Notes
None.
-/

public section
noncomputable section

namespace Papers.arxiv_2301_04380

open Filter Set
open scoped Topology ZeroAtInfty

universe u

namespace SemicrossedProduct

/-- If an associated ideal `I ~ {Xₙ}` of `SemicrossedProduct X φ hφ` has a bounded right
approximate unit, then `Xₙ = Xₙ₊₁` for every `n : ℕ`. -/
theorem forall_eq_succ_of_hasBoundedRightApproximateUnit
    {X : Type u} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    {φ : X → X} (hφ : IsProperMap φ)
    {I : NonUnitalSubalgebra ℂ (SemicrossedProduct X φ hφ)} {X_seq : ℕ → Set X}
    (hI : IsAssociatedIdeal hφ I X_seq)
    (hrau : NormedRing.HasBoundedRightApproximateUnit ↥I) :
    ∀ n : ℕ, X_seq n = X_seq (n + 1) := by
  classical
  obtain ⟨hX, rfl⟩ := hI
  obtain ⟨Λ, hne, hpre, hdir, v, _, _, _, ht⟩ := hrau
  let _ : Nonempty Λ := hne
  let _ : Preorder Λ := hpre
  let _ : IsDirected Λ (· ≤ ·) := hdir
  by_contra hne_all
  have hex : ∃ n : ℕ, X_seq n ≠ X_seq (n + 1) := not_forall.mp hne_all
  let n₀ : ℕ := Nat.find hex
  have hn₀_ne : X_seq n₀ ≠ X_seq (n₀ + 1) := Nat.find_spec hex
  have hprefix (k : ℕ) (hk : k ≤ n₀) : X_seq k = X_seq 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      exact (not_not.mp (Nat.find_min hex hk)).symm.trans (ih (Nat.le_of_succ_le hk))
  have hnot_sub : ¬ X_seq n₀ ⊆ X_seq (n₀ + 1) :=
    fun hsub ↦ hn₀_ne (Subset.antisymm hsub (hX.subset_pred n₀))
  obtain ⟨x₀, hx₀_in, hx₀_not⟩ := Set.not_subset.mp hnot_sub
  have hx₀_zero : x₀ ∈ X_seq 0 := (hprefix n₀ le_rfl) ▸ hx₀_in
  obtain ⟨f, hfx₀, hf_zero, -⟩ :=
    exists_zeroAtInfty_apply_eq_one_eqOn_zero (hX.isClosed (n₀ + 1)) hx₀_not
  let A : ↥(idealOfSetSeq hφ hX) :=
    ⟨monomial hφ (n₀ + 1) f, (monomial_mem_idealOfSetSeq_iff hφ hX (n₀ + 1) f).mpr hf_zero⟩
  have hgap : ∀ i : Λ, (1 : ℝ) ≤ ‖A * v i - A‖ := fun i ↦ by
    have hv0 : fourierCoeff hφ 0 (v i).1 x₀ = 0 :=
      (mem_idealOfSetSeq_iff hφ hX (v i).1).mp (v i).2 0 x₀ hx₀_zero
    have hcoeff : fourierCoeff hφ (n₀ + 1) (A.1 * (v i).1 - A.1) =
        f * fourierCoeff hφ 0 (v i).1 - f := by
      rw [map_sub]
      simp [A]
    have hpt := ZeroAtInftyContinuousMap.norm_coe_le_norm (f * fourierCoeff hφ 0 (v i).1 - f) x₀
    have hval : (f * fourierCoeff hφ 0 (v i).1 - f) x₀ = -1 := by
      simp [hfx₀, hv0]
    rw [hval, norm_neg, norm_one] at hpt
    exact hpt.trans (by
      rw [← hcoeff]
      exact norm_fourierCoeff_le hφ (n₀ + 1) (A.1 * (v i).1 - A.1))
  obtain ⟨i, hi⟩ := (Metric.tendsto_nhds.1 (ht A) 1 zero_lt_one).exists
  rw [dist_eq_norm] at hi
  exact (hgap i).not_gt hi

/-- If `I ~ {Xₙ}` is an associated ideal of `SemicrossedProduct X φ hφ` with `Xₙ = Xₙ₊₁` for all
`n : ℕ`, then `I` admits a contractive right approximate unit `{U⁰ u_λ}` built from a contractive
approximate unit `{u_λ}` of `C₀(X, ℂ)` vanishing on `X₀`. -/
theorem hasContractiveRightApproximateUnit_of_forall_eq_succ
    {X : Type u} [TopologicalSpace X] [T2Space X] {φ : X → X} (hφ : IsProperMap φ)
    {I : NonUnitalSubalgebra ℂ (SemicrossedProduct X φ hφ)} {X_seq : ℕ → Set X}
    (hI : IsAssociatedIdeal hφ I X_seq) (heq : ∀ n : ℕ, X_seq n = X_seq (n + 1)) :
    NormedRing.HasContractiveRightApproximateUnit ↥I := by
  obtain ⟨hX, rfl⟩ := hI
  have hconst (n : ℕ) : X_seq n = X_seq 0 := by
    induction n with
    | zero => rfl
    | succ n ih => exact (heq n).symm.trans ih
  obtain ⟨Λ, hne, hpre, hdir, u, hu_vanish, hu_norm, hu_tend⟩ :=
    ZeroAtInftyContinuousMap.exists_net_contractiveApproximateUnit_vanishing (hX.isClosed 0)
  let _ : Nonempty Λ := hne
  let _ : Preorder Λ := hpre
  let _ : IsDirected Λ (· ≤ ·) := hdir
  let U₀ : Λ → ↥(idealOfSetSeq hφ hX) := fun i ↦
    ⟨monomial hφ 0 (u i), (monomial_mem_idealOfSetSeq_iff hφ hX 0 (u i)).mpr (hu_vanish i)⟩
  refine NormedRing.HasContractiveRightApproximateUnit.of_net U₀ (fun i ↦ by
      change ‖monomial hφ 0 (u i)‖ ≤ 1
      rw [norm_monomial]
      exact hu_norm i) (fun A ↦ ?_)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.1 (tendsto_cesaroMean hφ A.1) (ε / 4) (by linarith)).exists
  rw [dist_comm, dist_eq_norm] at hk
  let Abar : SemicrossedProduct X φ hφ := cesaroMean hφ k A.1
  have hAbar_mem : Abar ∈ idealOfSetSeq hφ hX := cesaroMean_mem_idealOfSetSeq hφ hX A.2 k
  let g : ℕ → C₀(X, ℂ) := fun l ↦ fourierCoeff hφ l Abar
  have hg_vanish (l : ℕ) : ∀ x ∈ X_seq 0, g l x = 0 := fun x hx ↦
    (mem_idealOfSetSeq_iff hφ hX Abar).mp hAbar_mem l x (hconst l ▸ hx)
  have hfin_ev : ∀ᶠ i in atTop,
      ∀ l ∈ Finset.range (k + 1), dist (g l * u i) (g l) < ε / (2 * ((k : ℝ) + 1)) := by
    rw [Filter.eventually_all_finset]
    intro l _
    exact Metric.tendsto_nhds.1 (hu_tend (g l) (hg_vanish l)).2
      (ε / (2 * ((k : ℝ) + 1))) (div_pos hε (by positivity))
  refine hfin_ev.mono fun i hi ↦ ?_
  have hmid : ‖Abar * monomial hφ 0 (u i) - Abar‖ < ε / 2 := by
    have hsum_eq : Abar * monomial hφ 0 (u i) - Abar =
        ∑ l ∈ Finset.range (k + 1), monomial hφ l (g l * u i - g l) := by
      have hexp : Abar = ∑ l ∈ Finset.range (k + 1), monomial hφ l (g l) :=
        cesaroMean_eq_sum_monomial hφ k A.1
      conv_lhs => rw [hexp]
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [monomial_mul_monomial, add_zero, shiftEndo_zero, monomial_sub]
    calc ‖Abar * monomial hφ 0 (u i) - Abar‖
        = ‖∑ l ∈ Finset.range (k + 1), monomial hφ l (g l * u i - g l)‖ := by rw [hsum_eq]
      _ ≤ ∑ l ∈ Finset.range (k + 1), ‖monomial hφ l (g l * u i - g l)‖ := norm_sum_le _ _
      _ = ∑ l ∈ Finset.range (k + 1), ‖g l * u i - g l‖ := by simp_rw [norm_monomial]
      _ < ∑ _l ∈ Finset.range (k + 1), ε / (2 * ((k : ℝ) + 1)) := by
          refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩ ?_
          intro l hl
          simpa only [dist_eq_norm] using hi l hl
      _ = ε / 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
          push_cast
          field_simp [hk1]
  have hleft : ‖(A.1 - Abar) * monomial hφ 0 (u i)‖ < ε / 4 := calc
    ‖(A.1 - Abar) * monomial hφ 0 (u i)‖
        ≤ ‖A.1 - Abar‖ * ‖monomial hφ 0 (u i)‖ := norm_mul_le _ _
    _ = ‖A.1 - Abar‖ * ‖u i‖ := by rw [norm_monomial]
    _ ≤ ‖A.1 - Abar‖ * 1 := mul_le_mul_of_nonneg_left (hu_norm i) (norm_nonneg _)
    _ < ε / 4 := by simpa only [mul_one] using hk
  have hright : ‖Abar - A.1‖ < ε / 4 := by simpa only [norm_sub_rev] using hk
  rw [dist_eq_norm]
  change ‖A.1 * monomial hφ 0 (u i) - A.1‖ < ε
  have hdecomp : A.1 * monomial hφ 0 (u i) - A.1 =
      (A.1 - Abar) * monomial hφ 0 (u i) + (Abar * monomial hφ 0 (u i) - Abar) + (Abar - A.1) := by
    rw [sub_mul]
    abel
  calc ‖A.1 * monomial hφ 0 (u i) - A.1‖
      = ‖(A.1 - Abar) * monomial hφ 0 (u i) + (Abar * monomial hφ 0 (u i) - Abar) +
          (Abar - A.1)‖ := by rw [hdecomp]
    _ ≤ ‖(A.1 - Abar) * monomial hφ 0 (u i)‖ + ‖Abar * monomial hφ 0 (u i) - Abar‖ +
          ‖Abar - A.1‖ := by grw [norm_add_le, norm_add_le]
    _ < ε / 4 + ε / 2 + ε / 4 := add_lt_add (add_lt_add hleft hmid) hright
    _ = ε := by ring

/-- Characterization of associated ideals `I ~ {Xₙ}` with a bounded right approximate unit:
`I` has a bounded right approximate unit iff `Xₙ = Xₙ₊₁` for all `n : ℕ`. -/
theorem hasBoundedRightApproximateUnit_iff_forall_eq_succ
    {X : Type u} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    {φ : X → X} (hφ : IsProperMap φ)
    {I : NonUnitalSubalgebra ℂ (SemicrossedProduct X φ hφ)} {X_seq : ℕ → Set X}
    (hI : IsAssociatedIdeal hφ I X_seq) :
    NormedRing.HasBoundedRightApproximateUnit ↥I ↔ ∀ n : ℕ, X_seq n = X_seq (n + 1) :=
  ⟨forall_eq_succ_of_hasBoundedRightApproximateUnit hφ hI, fun h ↦
    (hasContractiveRightApproximateUnit_of_forall_eq_succ hφ hI h).hasBoundedRightApproximateUnit⟩

/-- Characterization of associated ideals `I ~ {Xₙ}` with a contractive right approximate unit:
`I` has a contractive right approximate unit iff `Xₙ = Xₙ₊₁` for all `n : ℕ`. -/
theorem hasContractiveRightApproximateUnit_iff_forall_eq_succ
    {X : Type u} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    {φ : X → X} (hφ : IsProperMap φ)
    {I : NonUnitalSubalgebra ℂ (SemicrossedProduct X φ hφ)} {X_seq : ℕ → Set X}
    (hI : IsAssociatedIdeal hφ I X_seq) :
    NormedRing.HasContractiveRightApproximateUnit ↥I ↔ ∀ n : ℕ, X_seq n = X_seq (n + 1) :=
  ⟨fun h ↦ forall_eq_succ_of_hasBoundedRightApproximateUnit hφ hI h.hasBoundedRightApproximateUnit,
    hasContractiveRightApproximateUnit_of_forall_eq_succ hφ hI⟩

/-- For any associated ideal `I ~ {Xₙ}` of `SemicrossedProduct X φ hφ`, having a contractive
right approximate unit is equivalent to having a bounded right approximate unit. -/
theorem hasContractiveRightApproximateUnit_iff_hasBoundedRightApproximateUnit
    {X : Type u} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    {φ : X → X} (hφ : IsProperMap φ)
    {I : NonUnitalSubalgebra ℂ (SemicrossedProduct X φ hφ)} {X_seq : ℕ → Set X}
    (hI : IsAssociatedIdeal hφ I X_seq) :
    NormedRing.HasContractiveRightApproximateUnit ↥I ↔
      NormedRing.HasBoundedRightApproximateUnit ↥I :=
  (hasContractiveRightApproximateUnit_iff_forall_eq_succ hφ hI).trans
    (hasBoundedRightApproximateUnit_iff_forall_eq_succ hφ hI).symm

end SemicrossedProduct

end Papers.arxiv_2301_04380
