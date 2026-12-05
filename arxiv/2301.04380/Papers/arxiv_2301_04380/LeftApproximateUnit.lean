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

import PaperLib.Topology.ContinuousMap.Cocompact.Density
import PaperLib.Topology.ContinuousMap.Cocompact.Order

/-!
# Ideals with Left Approximate Unit in Semicrossed Products

Dynamical characterization of associated closed two-sided ideals
$\mathcal{I} \sim \{X_n\}_{n=0}^\infty$ in the semicrossed product $C_0(X) \times_\phi \mathbb{Z}_+$
admitting a bounded (equivalently, contractive) left approximate unit, formalized in Lean with
standard axioms:

1. **General characterization**: For a nonzero ideal $\mathcal{I} \sim \{X_n\}_{n=0}^\infty$ under a
   proper continuous surjection $\phi : X \to X$ on a locally compact Hausdorff space $X$, the
   existence of a bounded left approximate unit in $\mathcal{I}$ is equivalent both to
   $X_0 \subsetneq X$ together with $\phi^n(X \setminus X_n) = X \setminus X_0$ for all
   $n \in \mathbb{N}$, and to $\phi(X \setminus X_1) = X \setminus X_0$ together with
   $\phi(X_{n+1} \setminus X_{n+2}) = X_n \setminus X_{n+1}$ for all $n \in \mathbb{N}$
   (`hasBoundedLeftApproximateUnit_tfae`, `hasBoundedLeftApproximateUnit_iff_iterate_image_compl`,
   `hasBoundedLeftApproximateUnit_iff_diff_image`).
2. **Automatic contractivity**: For any associated ideal $\mathcal{I} \sim \{X_n\}_{n=0}^\infty$
   (without requiring $\mathcal{I} \neq 0$ or surjectivity of $\phi$), $\mathcal{I}$ admits a
   contractive left approximate unit whenever $\phi^n(X \setminus X_n) \subseteq X \setminus X_0$
   for all $n \in \mathbb{N}$, so bounded and contractive left approximate units coincide
   (`hasContractiveLeftApproximateUnit_of_iterate_image_compl`,
   `hasContractiveLeftApproximateUnit_iff_hasBoundedLeftApproximateUnit`).
3. **Sequence dichotomy and constant-sequence ideals**: Any associated ideal with a bounded left
   approximate unit under a proper surjection satisfies either $X_{n+1} = X_n$ for all $n$ or
   $X_{n+1} \subsetneq X_n$ for all $n$
   (`forall_eq_or_forall_ssubset_of_hasBoundedLeftApproximateUnit`). For a nonzero constant-sequence
   ideal $\mathcal{I} \sim \{X_0\}$, having a bounded left approximate unit is equivalent to
   $\phi(X_0) = X_0$ and $\phi(X \setminus X_0) = X \setminus X_0$
   (`hasBoundedLeftApproximateUnit_const_iff`).
4. **Homeomorphism wandering-set decomposition**: When $\phi : X \simeq_t X$ is a homeomorphism, a
   nonzero associated ideal $\mathcal{I} \sim \{X_n\}_{n=0}^\infty$ admits a bounded left
   approximate unit if and only if $X_n = S \cup \bigcup_{k \ge n} \phi^{-k}(W)$ for a closed
   $\phi$-invariant proper subset $S \subsetneq X$ and a proper subset $W \subsetneq X$ whose
   strictly negative iterates $\{\phi^{-m}(W)\}_{m \ge 1}$ are pairwise disjoint and whose full
   $\mathbb{Z}$-orbit images are disjoint from $S$ (`hasBoundedLeftApproximateUnit_homeomorph_iff`).

## Main declarations (in `Papers.arxiv_2301_04380.SemicrossedProduct`)

- `iterate_image_compl_subset_of_hasBoundedLeftApproximateUnit`
- `ssubset_univ_and_iterate_image_compl_of_hasBoundedLeftApproximateUnit`
- `hasContractiveLeftApproximateUnit_of_iterate_image_compl`
- `hasContractiveLeftApproximateUnit_iff_hasBoundedLeftApproximateUnit`
- `diff_image_of_iterate_image_compl`
- `ssubset_univ_and_iterate_image_compl_of_diff_image`
- `hasBoundedLeftApproximateUnit_tfae`
- `hasBoundedLeftApproximateUnit_iff_iterate_image_compl`
- `hasBoundedLeftApproximateUnit_iff_diff_image`
- `forall_eq_or_forall_ssubset_of_hasBoundedLeftApproximateUnit`
- `hasBoundedLeftApproximateUnit_const_iff`
- `hasBoundedLeftApproximateUnit_homeomorph_iff`

## Source correspondence

- `main.tex` (`arXiv:2301.04380v1`), Section 2 (`lines 138–309`,
  `336–338`):
  -  (`lines 142–247`):
    `iterate_image_compl_subset_of_hasBoundedLeftApproximateUnit`,
    `ssubset_univ_and_iterate_image_compl_of_hasBoundedLeftApproximateUnit`,
    `hasContractiveLeftApproximateUnit_of_iterate_image_compl`,
    `diff_image_of_iterate_image_compl`,
    `ssubset_univ_and_iterate_image_compl_of_diff_image`,
    `hasBoundedLeftApproximateUnit_tfae`,
    `hasBoundedLeftApproximateUnit_iff_iterate_image_compl`,
    `hasBoundedLeftApproximateUnit_iff_diff_image`.
  - `line 253` (monotone stabilization versus strict-descent dichotomy):
    `forall_eq_or_forall_ssubset_of_hasBoundedLeftApproximateUnit`.
  -  (`lines 257–267`):
    `hasBoundedLeftApproximateUnit_const_iff`.
  - `lines 277–308` (homeomorphism wandering-set decomposition):
    `hasBoundedLeftApproximateUnit_homeomorph_iff`.
  - `lines 336–338` (automatic contractivity of left approximate units):
    `hasContractiveLeftApproximateUnit_iff_hasBoundedLeftApproximateUnit`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_04380

open Filter Set
open scoped Topology ZeroAtInfty

universe u

namespace SemicrossedProduct

/-! ### 1. Topological and set-sequence helpers -/

section TopologicalHelpers

variable {X : Type u} [TopologicalSpace X] {φ : X → X}

private lemma eq_bot_of_forall_eq_univ (hφ : IsProperMap φ)
    {I : NonUnitalSubalgebra ℂ (SemicrossedProduct X φ hφ)} {X_seq : ℕ → Set X}
    (hI : IsAssociatedIdeal hφ I X_seq) (huniv : ∀ n : ℕ, X_seq n = Set.univ) : I = ⊥ := by
  obtain ⟨hX, rfl⟩ := hI
  rw [eq_bot_iff]
  intro A hA
  rw [NonUnitalAlgebra.mem_bot, eq_zero_iff]
  intro n
  ext x
  exact (mem_idealOfSetSeq_iff hφ hX A).mp hA n x (by rw [huniv n]; trivial)

/-- Under a surjective proper map `φ`, if `φ^[n] '' (Set.univ \ X_seq n) = Set.univ \ X_seq 0` for
every `n`, then `φ '' (Set.univ \ X_seq 1) = Set.univ \ X_seq 0` and
`φ '' (X_seq (n + 1) \ X_seq (n + 2)) = X_seq n \ X_seq (n + 1)` for every `n`. -/
theorem diff_image_of_iterate_image_compl (hφ : IsProperMap φ) (hφ_surj : Function.Surjective φ)
    {I : NonUnitalSubalgebra ℂ (SemicrossedProduct X φ hφ)} {X_seq : ℕ → Set X}
    (hI : IsAssociatedIdeal hφ I X_seq)
    (h_iter : ∀ n : ℕ, φ^[n] '' (Set.univ \ X_seq n) = Set.univ \ X_seq 0) :
    φ '' (Set.univ \ X_seq 1) = Set.univ \ X_seq 0 ∧
      ∀ n : ℕ, φ '' (X_seq (n + 1) \ X_seq (n + 2)) = X_seq n \ X_seq (n + 1) := by
  have ⟨hX, _⟩ := hI
  have h_compl_sub (m : ℕ) : φ '' (Set.univ \ X_seq (m + 1)) ⊆ Set.univ \ X_seq m := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨mem_univ _, fun hφx ↦ ?_⟩
    have hmem0 : φ^[m + 1] x ∈ X_seq 0 := by
      rw [Function.iterate_succ_apply]
      exact hX.iterate_image_subset_zero m ⟨φ x, hφx, rfl⟩
    have hnot0 : φ^[m + 1] x ∈ Set.univ \ X_seq 0 := by
      rw [← h_iter (m + 1)]
      exact ⟨x, hx, rfl⟩
    exact hnot0.2 hmem0
  refine ⟨by simpa only [Function.iterate_one] using h_iter 1, fun n ↦ subset_antisymm ?_ ?_⟩
  · rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩
    exact ⟨hX.image_subset n ⟨x, hx1, rfl⟩,
      fun hφx ↦ (h_compl_sub (n + 1) ⟨x, ⟨mem_univ x, hx2⟩, rfl⟩).2 hφx⟩
  · rintro y ⟨hy0, hy1⟩
    obtain ⟨x, rfl⟩ := hφ_surj y
    have hx1 : x ∈ X_seq (n + 1) := by
      by_contra hx1
      exact (h_compl_sub n ⟨x, ⟨mem_univ x, hx1⟩, rfl⟩).2 hy0
    have hx2 : x ∉ X_seq (n + 2) := fun hx2 ↦ hy1 (hX.image_subset (n + 1) ⟨x, hx2, rfl⟩)
    exact ⟨x, ⟨hx1, hx2⟩, rfl⟩

/-- For a nonzero associated ideal `I ~ {Xₙ}`, if `φ '' (Set.univ \ X_seq 1) = Set.univ \ X_seq 0`
and `φ '' (X_seq (n + 1) \ X_seq (n + 2)) = X_seq n \ X_seq (n + 1)` for all `n`, then
`X_seq 0 ⊂ Set.univ` and `φ^[n] '' (Set.univ \ X_seq n) = Set.univ \ X_seq 0` for all `n`. -/
theorem ssubset_univ_and_iterate_image_compl_of_diff_image (hφ : IsProperMap φ)
    {I : NonUnitalSubalgebra ℂ (SemicrossedProduct X φ hφ)} {X_seq : ℕ → Set X}
    (hI : IsAssociatedIdeal hφ I X_seq) (hI_ne : I ≠ ⊥)
    (h1 : φ '' (Set.univ \ X_seq 1) = Set.univ \ X_seq 0)
    (hdiff : ∀ n : ℕ, φ '' (X_seq (n + 1) \ X_seq (n + 2)) = X_seq n \ X_seq (n + 1)) :
    X_seq 0 ⊂ Set.univ ∧ ∀ n : ℕ, φ^[n] '' (Set.univ \ X_seq n) = Set.univ \ X_seq 0 := by
  have ⟨hX, _⟩ := hI
  have hstep (n : ℕ) : φ '' (Set.univ \ X_seq (n + 1)) = Set.univ \ X_seq n := by
    induction n with
    | zero => exact h1
    | succ n ih =>
      have hdecomp :
          Set.univ \ X_seq (n + 2) =
            (Set.univ \ X_seq (n + 1)) ∪ (X_seq (n + 1) \ X_seq (n + 2)) := by
        ext x
        have hsub : x ∈ X_seq (n + 2) → x ∈ X_seq (n + 1) := fun h ↦ hX.subset_pred (n + 1) h
        simp only [Set.mem_sdiff, mem_univ, mem_union, true_and]
        tauto
      have hrecomb :
          (Set.univ \ X_seq n) ∪ (X_seq n \ X_seq (n + 1)) = Set.univ \ X_seq (n + 1) := by
        ext x
        have hsub : x ∈ X_seq (n + 1) → x ∈ X_seq n := fun h ↦ hX.subset_pred n h
        simp only [mem_union, Set.mem_sdiff, mem_univ, true_and]
        tauto
      rw [hdecomp, image_union, ih, hdiff n, hrecomb]
  have hiter (n : ℕ) : φ^[n] '' (Set.univ \ X_seq n) = Set.univ \ X_seq 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ, image_comp, hstep n, ih]
  refine ⟨ssubset_univ_iff.mpr fun h0 ↦ hI_ne (eq_bot_of_forall_eq_univ hφ hI fun n ↦ ?_), hiter⟩
  have hempty : φ^[n] '' (Set.univ \ X_seq n) = ∅ := by rw [hiter n, h0, Set.sdiff_self]
  exact univ_subset_iff.mp (Set.sdiff_eq_empty.mp (image_eq_empty.mp hempty))

end TopologicalHelpers

/-! ### 2. Characterization of left approximate units and automatic contractivity -/

section LeftApproximateUnit

variable {X : Type u} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] {φ : X → X}

/-- If an associated ideal `I ~ {Xₙ}` admits a bounded left approximate unit, then
`φ^[n] '' (Set.univ \ X_seq n) ⊆ Set.univ \ X_seq 0` for every `n : ℕ`. -/
theorem iterate_image_compl_subset_of_hasBoundedLeftApproximateUnit (hφ : IsProperMap φ)
    {I : NonUnitalSubalgebra ℂ (SemicrossedProduct X φ hφ)} {X_seq : ℕ → Set X}
    (hI : IsAssociatedIdeal hφ I X_seq)
    (h_lau : NormedRing.HasBoundedLeftApproximateUnit ↥I) (n : ℕ) :
    φ^[n] '' (Set.univ \ X_seq n) ⊆ Set.univ \ X_seq 0 := by
  obtain ⟨hX, rfl⟩ := hI
  obtain ⟨Λ, hne, hpre, hdir, u, -, -, -, hu_tend⟩ :=
    (NormedRing.hasBoundedLeftApproximateUnit_iff ↥(idealOfSetSeq hφ hX)).mp h_lau
  rintro _ ⟨x₀, hx₀, rfl⟩
  refine ⟨mem_univ _, fun hφx₀ ↦ ?_⟩
  obtain ⟨f, hfx₀, hf_van, -⟩ :=
    exists_zeroAtInfty_apply_eq_one_eqOn_zero (hX.isClosed n) hx₀.2
  let M : ↥(idealOfSetSeq hφ hX) :=
    ⟨monomial hφ n f, (monomial_mem_idealOfSetSeq_iff hφ hX n f).mpr hf_van⟩
  have hdist (i : Λ) : 1 ≤ dist (u i * M) M := by
    rw [Subtype.dist_eq, dist_eq_norm]
    have hu0 : fourierCoeff hφ 0 (u i).1 (φ^[n] x₀) = 0 :=
      (mem_idealOfSetSeq_iff hφ hX (u i).1).mp (u i).2 0 (φ^[n] x₀) hφx₀
    have heval : fourierCoeff hφ n ((u i).1 * monomial hφ n f - monomial hφ n f) x₀ = -1 := by
      rw [map_sub, fourierCoeff_mul_monomial_self, fourierCoeff_monomial_self]
      simp [hu0, hfx₀]
    calc (1 : ℝ) = ‖(-1 : ℂ)‖ := by simp
      _ = ‖fourierCoeff hφ n ((u i).1 * monomial hφ n f - monomial hφ n f) x₀‖ := by rw [heval]
      _ ≤ ‖fourierCoeff hφ n ((u i).1 * monomial hφ n f - monomial hφ n f)‖ :=
          ZeroAtInftyContinuousMap.norm_coe_le_norm _ x₀
      _ ≤ ‖(u i).1 * monomial hφ n f - monomial hφ n f‖ := norm_fourierCoeff_le hφ n _
  have hev := Metric.tendsto_nhds.mp (hu_tend M) 1 zero_lt_one
  obtain ⟨i, hi⟩ := (atTop_neBot (α := Λ)).nonempty_of_mem hev
  exact not_lt_of_ge (hdist i) hi

/-- Under a surjective proper map `φ`, if a nonzero associated ideal `I ~ {Xₙ}` admits a bounded
left approximate unit, then `X_seq 0 ⊂ Set.univ` and
`φ^[n] '' (Set.univ \ X_seq n) = Set.univ \ X_seq 0` for all `n : ℕ`. -/
theorem ssubset_univ_and_iterate_image_compl_of_hasBoundedLeftApproximateUnit
    (hφ : IsProperMap φ) (hφ_surj : Function.Surjective φ)
    {I : NonUnitalSubalgebra ℂ (SemicrossedProduct X φ hφ)} {X_seq : ℕ → Set X}
    (hI : IsAssociatedIdeal hφ I X_seq) (hI_ne : I ≠ ⊥)
    (h_lau : NormedRing.HasBoundedLeftApproximateUnit ↥I) :
    X_seq 0 ⊂ Set.univ ∧ ∀ n : ℕ, φ^[n] '' (Set.univ \ X_seq n) = Set.univ \ X_seq 0 := by
  have hsub := iterate_image_compl_subset_of_hasBoundedLeftApproximateUnit hφ hI h_lau
  have ⟨hX, _⟩ := hI
  refine ⟨ssubset_univ_iff.mpr fun h0 ↦ ?_, fun n ↦ subset_antisymm (hsub n) ?_⟩
  · obtain ⟨m, hm⟩ := (ne_bot_iff_of_isAssociatedIdeal hφ hI).mp hI_ne
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr (Set.sdiff_eq_empty.not.mpr fun h ↦
      hm (univ_subset_iff.mp h))
    have hmem := hsub m ⟨x, hx, rfl⟩
    rw [h0, Set.sdiff_self] at hmem
    exact hmem
  · rintro y ⟨-, hy0⟩
    obtain ⟨x, rfl⟩ := (hφ_surj.iterate n) y
    refine ⟨x, ⟨mem_univ x, fun hxn ↦ hy0 (hX.iterate_image_subset_zero n ⟨x, hxn, rfl⟩)⟩, rfl⟩

private lemma exists_bump_for_coeff (hφ : IsProperMap φ) {X_seq : ℕ → Set X}
    (hX : IsAdmissibleSetSeq φ X_seq)
    (h_im : ∀ n : ℕ, φ^[n] '' (Set.univ \ X_seq n) ⊆ Set.univ \ X_seq 0)
    (l : ℕ) {g : C₀(X, ℂ)} (hg_van : ∀ x ∈ X_seq l, g x = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : C₀(X, ℂ), (∀ x : X, δ ≤ ‖g x‖ → w (φ^[l] x) = 1) ∧ ∀ x ∈ X_seq 0, w x = 0 := by
  let D : Set X := {x : X | δ ≤ ‖g x‖}
  have hD_comp : IsCompact D := isCompact_superlevel g hδ
  have hD_sub : D ⊆ Set.univ \ X_seq l := fun x hx ↦ ⟨mem_univ x, fun hxl ↦ by
    have hx' : δ ≤ ‖g x‖ := hx
    rw [hg_van x hxl, norm_zero] at hx'
    exact not_lt_of_ge hx' hδ⟩
  have hK_comp : IsCompact (φ^[l] '' D) := hD_comp.image (isProperMap_iterate hφ l).continuous
  have hK_open_sub : φ^[l] '' D ⊆ (X_seq 0)ᶜ := fun y hy ↦
    (h_im l (image_mono hD_sub hy)).2
  obtain ⟨v, hvK, hv_supp, -⟩ :=
    ZeroAtInftyContinuousMap.exists_eqOn_one_of_isCompact_subset_isOpen
      hK_comp (hX.isClosed 0).isOpen_compl hK_open_sub
  refine ⟨ZeroAtInftyContinuousMap.ofRealLI X ℂ v,
    fun x hx ↦ by simp [hvK ⟨x, hx, rfl⟩], fun x hx0 ↦ ?_⟩
  have hvx : v x = 0 := Function.notMem_support.mp fun hs ↦ hv_supp hs hx0
  simp [hvx]

/-- If an associated ideal `I ~ {Xₙ}` satisfies
`φ^[n] '' (Set.univ \ X_seq n) ⊆ Set.univ \ X_seq 0` for all `n : ℕ`, then `I` admits a contractive
left approximate unit formed by degree-`0` monomials from a contractive approximate unit of
`C₀(X \ X_seq 0, ℂ)`. -/
theorem hasContractiveLeftApproximateUnit_of_iterate_image_compl (hφ : IsProperMap φ)
    {I : NonUnitalSubalgebra ℂ (SemicrossedProduct X φ hφ)} {X_seq : ℕ → Set X}
    (hI : IsAssociatedIdeal hφ I X_seq)
    (h_im : ∀ n : ℕ, φ^[n] '' (Set.univ \ X_seq n) ⊆ Set.univ \ X_seq 0) :
    NormedRing.HasContractiveLeftApproximateUnit ↥I := by
  obtain ⟨hX, rfl⟩ := hI
  obtain ⟨Λ, hne, hpre, hdir, u, hu_van, hu_norm, hu_approx⟩ :=
    ZeroAtInftyContinuousMap.exists_net_contractiveApproximateUnit_vanishing (hX.isClosed 0)
  let U₀ : Λ → ↥(idealOfSetSeq hφ hX) := fun i ↦
    ⟨monomial hφ 0 (u i), (monomial_mem_idealOfSetSeq_iff hφ hX 0 (u i)).mpr (hu_van i)⟩
  refine NormedRing.HasContractiveLeftApproximateUnit.of_net U₀
    (fun i ↦ by simpa [U₀] using hu_norm i) fun A ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ :=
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
  have hex (l : ℕ) :
      ∃ w : C₀(X, ℂ), (∀ x : X, δ ≤ ‖g l x‖ → w (φ^[l] x) = 1) ∧ ∀ x ∈ X_seq 0, w x = 0 :=
    exists_bump_for_coeff hφ hX h_im l ((mem_idealOfSetSeq_iff hφ hX _).mp hg_mem l) hδ
  choose w hw_one hw_van using hex
  have hev : ∀ᶠ i in atTop, ∀ l ∈ Finset.range (k + 1), ‖u i * w l - w l‖ < δ / M_norm := by
    rw [eventually_all_finset]
    intro l _
    simpa only [dist_eq_norm] using
      Metric.tendsto_nhds.mp (hu_approx (w l) (hw_van l)).1 (δ / M_norm) (by positivity)
  refine hev.mono fun i hi ↦ ?_
  rw [Subtype.dist_eq, dist_eq_norm]
  have hsum_eq : monomial hφ 0 (u i) * cesaroMean hφ k A.1 - cesaroMean hφ k A.1 =
      ∑ l ∈ Finset.range (k + 1), monomial hφ l (shiftEndo hφ l (u i) * g l - g l) := by
    nth_rw 1 [cesaroMean_eq_sum_monomial hφ k A.1]
    nth_rw 2 [cesaroMean_eq_sum_monomial hφ k A.1]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [monomial_mul_monomial, zero_add, ← monomial_sub]
  have hmid : ‖monomial hφ 0 (u i) * cesaroMean hφ k A.1 - cesaroMean hφ k A.1‖ ≤ ε / 2 := by
    rw [hsum_eq]
    calc ‖∑ l ∈ Finset.range (k + 1), monomial hφ l (shiftEndo hφ l (u i) * g l - g l)‖
        ≤ ∑ l ∈ Finset.range (k + 1), ‖monomial hφ l (shiftEndo hφ l (u i) * g l - g l)‖ :=
          norm_sum_le _ _
      _ = ∑ l ∈ Finset.range (k + 1), ‖shiftEndo hφ l (u i) * g l - g l‖ := by
          simp_rw [norm_monomial]
      _ ≤ ∑ _l ∈ Finset.range (k + 1), 2 * δ := Finset.sum_le_sum fun l hl ↦
          norm_shiftEndo_mul_sub_le hφ l (hu_norm i) hM_pos
            ((norm_fourierCoeff_le hφ l _).trans
              ((norm_cesaroMean_le hφ k A.1).trans (le_max_left _ _)))
            hδ (hw_one l) (hi l hl)
      _ = ε / 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          dsimp only [δ]
          have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
          push_cast
          field_simp [hk1]
          ring
  have hleft : ‖monomial hφ 0 (u i) * (A.1 - cesaroMean hφ k A.1)‖ < ε / 4 := by
    calc ‖monomial hφ 0 (u i) * (A.1 - cesaroMean hφ k A.1)‖
        ≤ ‖monomial hφ 0 (u i)‖ * ‖A.1 - cesaroMean hφ k A.1‖ := norm_mul_le _ _
      _ ≤ 1 * ‖A.1 - cesaroMean hφ k A.1‖ := by
          rw [norm_monomial]
          exact mul_le_mul_of_nonneg_right (hu_norm i) (norm_nonneg _)
      _ < ε / 4 := by linarith
  calc ‖(U₀ i * A).1 - A.1‖
      = ‖monomial hφ 0 (u i) * (A.1 - cesaroMean hφ k A.1) +
          (monomial hφ 0 (u i) * cesaroMean hφ k A.1 - cesaroMean hφ k A.1) +
          (cesaroMean hφ k A.1 - A.1)‖ := by
        change ‖monomial hφ 0 (u i) * A.1 - A.1‖ = _
        congr 1
        noncomm_ring
    _ ≤ ‖monomial hφ 0 (u i) * (A.1 - cesaroMean hφ k A.1)‖ +
          ‖monomial hφ 0 (u i) * cesaroMean hφ k A.1 - cesaroMean hφ k A.1‖ +
          ‖A.1 - cesaroMean hφ k A.1‖ := by
        grw [norm_add_le, norm_add_le, norm_sub_rev (cesaroMean hφ k A.1) A.1]
    _ < ε / 4 + ε / 2 + ε / 4 := by linarith
    _ = ε := by ring

/-- An associated ideal `I ~ {Xₙ}` admits a contractive left approximate unit if and only if it
admits a bounded left approximate unit. -/
theorem hasContractiveLeftApproximateUnit_iff_hasBoundedLeftApproximateUnit (hφ : IsProperMap φ)
    {I : NonUnitalSubalgebra ℂ (SemicrossedProduct X φ hφ)} {X_seq : ℕ → Set X}
    (hI : IsAssociatedIdeal hφ I X_seq) :
    NormedRing.HasContractiveLeftApproximateUnit ↥I ↔
      NormedRing.HasBoundedLeftApproximateUnit ↥I :=
  ⟨NormedRing.HasContractiveLeftApproximateUnit.hasBoundedLeftApproximateUnit, fun h ↦
    hasContractiveLeftApproximateUnit_of_iterate_image_compl hφ hI
      (iterate_image_compl_subset_of_hasBoundedLeftApproximateUnit hφ hI h)⟩

/-- Three-way characterization of nonzero associated ideals `I ~ {Xₙ}` with a bounded left
approximate unit under a proper continuous surjection `φ`:
1. `I` has a bounded left approximate unit;
2. `X_seq 0 ⊂ Set.univ` and `φ^[n] '' (Set.univ \ X_seq n) = Set.univ \ X_seq 0` for all `n : ℕ`;
3. `φ '' (Set.univ \ X_seq 1) = Set.univ \ X_seq 0` and
   `φ '' (X_seq (n + 1) \ X_seq (n + 2)) = X_seq n \ X_seq (n + 1)` for all `n : ℕ`. -/
theorem hasBoundedLeftApproximateUnit_tfae (hφ : IsProperMap φ) (hφ_surj : Function.Surjective φ)
    {I : NonUnitalSubalgebra ℂ (SemicrossedProduct X φ hφ)} {X_seq : ℕ → Set X}
    (hI : IsAssociatedIdeal hφ I X_seq) (hI_ne : I ≠ ⊥) :
    List.TFAE [
      NormedRing.HasBoundedLeftApproximateUnit ↥I,
      X_seq 0 ⊂ Set.univ ∧ ∀ n : ℕ, φ^[n] '' (Set.univ \ X_seq n) = Set.univ \ X_seq 0,
      φ '' (Set.univ \ X_seq 1) = Set.univ \ X_seq 0 ∧
        ∀ n : ℕ, φ '' (X_seq (n + 1) \ X_seq (n + 2)) = X_seq n \ X_seq (n + 1)] := by
  tfae_have 1 → 2 :=
    ssubset_univ_and_iterate_image_compl_of_hasBoundedLeftApproximateUnit hφ hφ_surj hI hI_ne
  tfae_have 2 → 1 := fun ⟨_, h_iter⟩ ↦
    (hasContractiveLeftApproximateUnit_of_iterate_image_compl hφ hI
      fun n ↦ (h_iter n).subset).hasBoundedLeftApproximateUnit
  tfae_have 2 → 3 := fun ⟨_, h_iter⟩ ↦ diff_image_of_iterate_image_compl hφ hφ_surj hI h_iter
  tfae_have 3 → 2 := fun ⟨h1, hdiff⟩ ↦
    ssubset_univ_and_iterate_image_compl_of_diff_image hφ hI hI_ne h1 hdiff
  tfae_finish

/-- A nonzero associated ideal `I ~ {Xₙ}` under a proper continuous surjection `φ` has a bounded
left approximate unit if and only if `X_seq 0 ⊂ Set.univ` and
`φ^[n] '' (Set.univ \ X_seq n) = Set.univ \ X_seq 0` for all `n : ℕ`. -/
theorem hasBoundedLeftApproximateUnit_iff_iterate_image_compl (hφ : IsProperMap φ)
    (hφ_surj : Function.Surjective φ) {I : NonUnitalSubalgebra ℂ (SemicrossedProduct X φ hφ)}
    {X_seq : ℕ → Set X} (hI : IsAssociatedIdeal hφ I X_seq) (hI_ne : I ≠ ⊥) :
    NormedRing.HasBoundedLeftApproximateUnit ↥I ↔
      X_seq 0 ⊂ Set.univ ∧ ∀ n : ℕ, φ^[n] '' (Set.univ \ X_seq n) = Set.univ \ X_seq 0 :=
  (hasBoundedLeftApproximateUnit_tfae hφ hφ_surj hI hI_ne).out 1 2

/-- A nonzero associated ideal `I ~ {Xₙ}` under a proper continuous surjection `φ` has a bounded
left approximate unit if and only if `φ '' (Set.univ \ X_seq 1) = Set.univ \ X_seq 0` and
`φ '' (X_seq (n + 1) \ X_seq (n + 2)) = X_seq n \ X_seq (n + 1)` for all `n : ℕ`. -/
theorem hasBoundedLeftApproximateUnit_iff_diff_image (hφ : IsProperMap φ)
    (hφ_surj : Function.Surjective φ) {I : NonUnitalSubalgebra ℂ (SemicrossedProduct X φ hφ)}
    {X_seq : ℕ → Set X} (hI : IsAssociatedIdeal hφ I X_seq) (hI_ne : I ≠ ⊥) :
    NormedRing.HasBoundedLeftApproximateUnit ↥I ↔
      φ '' (Set.univ \ X_seq 1) = Set.univ \ X_seq 0 ∧
        ∀ n : ℕ, φ '' (X_seq (n + 1) \ X_seq (n + 2)) = X_seq n \ X_seq (n + 1) :=
  (hasBoundedLeftApproximateUnit_tfae hφ hφ_surj hI hI_ne).out 1 3

/-! ### 3. Sequence dichotomy and constant-sequence ideals -/

/-- Under a proper continuous surjection `φ`, if an associated ideal `I ~ {Xₙ}` has a bounded left
approximate unit, then either `X_seq (n + 1) = X_seq n` for all `n : ℕ` or
`X_seq (n + 1) ⊂ X_seq n` for all `n : ℕ`. -/
theorem forall_eq_or_forall_ssubset_of_hasBoundedLeftApproximateUnit (hφ : IsProperMap φ)
    (hφ_surj : Function.Surjective φ) {I : NonUnitalSubalgebra ℂ (SemicrossedProduct X φ hφ)}
    {X_seq : ℕ → Set X} (hI : IsAssociatedIdeal hφ I X_seq)
    (h_lau : NormedRing.HasBoundedLeftApproximateUnit ↥I) :
    (∀ n : ℕ, X_seq (n + 1) = X_seq n) ∨ (∀ n : ℕ, X_seq (n + 1) ⊂ X_seq n) := by
  by_cases hI_bot : I = ⊥
  · left
    have huniv := (eq_bot_iff_of_isAssociatedIdeal hφ hI).mp hI_bot
    intro n
    rw [huniv (n + 1), huniv n]
  · have ⟨hX, _⟩ := hI
    obtain ⟨-, hdiff⟩ :=
      (hasBoundedLeftApproximateUnit_iff_diff_image hφ hφ_surj hI hI_bot).mp h_lau
    have hemp_iff (n : ℕ) : X_seq n \ X_seq (n + 1) = ∅ ↔ X_seq 0 \ X_seq 1 = ∅ := by
      induction n with
      | zero => rfl
      | succ n ih => rw [← image_eq_empty (f := φ), hdiff n, ih]
    by_cases h01 : X_seq 0 \ X_seq 1 = ∅
    · left
      intro n
      exact subset_antisymm (hX.subset_pred n) (sdiff_eq_empty.mp ((hemp_iff n).mpr h01))
    · right
      intro n
      refine ssubset_of_subset_not_subset (hX.subset_pred n) fun hsub ↦ ?_
      exact h01 ((hemp_iff n).mp (sdiff_eq_empty.mpr hsub))

/-- A nonzero constant-sequence associated ideal `I ~ {X₀}` under a proper continuous surjection `φ`
has a bounded left approximate unit if and only if `φ '' X₀ = X₀` and
`φ '' (Set.univ \ X₀) = Set.univ \ X₀`. -/
theorem hasBoundedLeftApproximateUnit_const_iff (hφ : IsProperMap φ)
    (hφ_surj : Function.Surjective φ) {I : NonUnitalSubalgebra ℂ (SemicrossedProduct X φ hφ)}
    {X₀ : Set X} (hI : IsAssociatedConstIdeal hφ I X₀) (hI_ne : I ≠ ⊥) :
    NormedRing.HasBoundedLeftApproximateUnit ↥I ↔
      φ '' X₀ = X₀ ∧ φ '' (Set.univ \ X₀) = Set.univ \ X₀ := by
  have ⟨hX, _⟩ := hI
  constructor
  · intro hlau
    obtain ⟨-, h_iter⟩ :=
      (hasBoundedLeftApproximateUnit_iff_iterate_image_compl hφ hφ_surj hI hI_ne).mp hlau
    have hcompl : φ '' (Set.univ \ X₀) = Set.univ \ X₀ := by
      simpa only [Function.iterate_one] using h_iter 1
    refine ⟨subset_antisymm (hX.image_subset 0) fun y hy ↦ ?_, hcompl⟩
    obtain ⟨x, rfl⟩ := hφ_surj y
    refine ⟨x, ?_, rfl⟩
    by_contra hx
    have hmem : φ x ∈ Set.univ \ X₀ := hcompl ▸ ⟨x, ⟨mem_univ x, hx⟩, rfl⟩
    exact hmem.2 hy
  · rintro ⟨-, hcompl⟩
    refine (hasBoundedLeftApproximateUnit_iff_iterate_image_compl hφ hφ_surj hI hI_ne).mpr
      ⟨ssubset_univ_iff.mpr ?_, fun n ↦ ?_⟩
    · obtain ⟨_, hn⟩ := (ne_bot_iff_of_isAssociatedIdeal hφ hI).mp hI_ne
      exact hn
    · induction n with
      | zero => simp
      | succ n ih => rw [Function.iterate_succ, image_comp, hcompl, ih]

end LeftApproximateUnit

/-! ### 4. Homeomorphism wandering-set decomposition -/

section HomeomorphHelpers

variable {X : Type u} [TopologicalSpace X]

private lemma homeomorph_coe_one : (⇑(1 : X ≃ₜ X)) = id := rfl

private lemma homeomorph_pow_apply (φ : X ≃ₜ X) (n : ℕ) :
    ∀ x : X, (φ ^ n) x = (⇑φ)^[n] x := by
  induction n with
  | zero => intro x; simp
  | succ n ih => intro x; rw [pow_succ, Homeomorph.mul_apply, ih, Function.iterate_succ_apply]

private lemma homeomorph_zpow_natCast_image (φ : X ≃ₜ X) (n : ℕ) (A : Set X) :
    ⇑(φ ^ (n : ℤ)) '' A = (⇑φ)^[n] '' A := by
  rw [zpow_natCast]
  ext y
  simp [homeomorph_pow_apply]

private lemma homeomorph_zpow_image_add (φ : X ≃ₜ X) (a b : ℤ) (A : Set X) :
    ⇑(φ ^ (a + b)) '' A = ⇑(φ ^ a) '' (⇑(φ ^ b) '' A) := by
  rw [zpow_add, ← image_comp]
  rfl

private lemma homeomorph_zpow_image_invariant (φ : X ≃ₜ X) {S : Set X} (hφS : ⇑φ '' S = S) :
    ∀ k : ℤ, ⇑(φ ^ k) '' S = S := by
  have hnat (n : ℕ) : ⇑(φ ^ (n : ℤ)) '' S = S := by
    induction n with
    | zero => simp [homeomorph_coe_one]
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, homeomorph_zpow_image_add, zpow_one, hφS, ih]
  intro k
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact hnat n
  · nth_rw 1 [← hnat n]
    rw [← homeomorph_zpow_image_add, neg_add_cancel, zpow_zero, homeomorph_coe_one, image_id]

end HomeomorphHelpers

section HomeomorphCharacterization

variable {X : Type u} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]

/-- When `φ : X ≃ₜ X` is a homeomorphism, a nonzero associated ideal `I ~ {Xₙ}` has a bounded left
approximate unit if and only if there exist proper subsets `S, W ⊂ Set.univ` with `S` closed and
`φ`-invariant (`⇑φ '' S = S`), the negative-iterate images `{⇑(φ ^ (-m)) '' W}_{m ≥ 1}` pairwise
disjoint, `(⇑(φ ^ k) '' W) ∩ S = ∅` for all `k : ℤ`, and
`X_seq n = S ∪ ⋃ k ≥ n, ⇑(φ ^ (-k)) '' W` for all `n : ℕ`. -/
theorem hasBoundedLeftApproximateUnit_homeomorph_iff (φ : X ≃ₜ X)
    {I : NonUnitalSubalgebra ℂ (SemicrossedProduct X ⇑φ φ.isProperMap)} {X_seq : ℕ → Set X}
    (hI : IsAssociatedIdeal φ.isProperMap I X_seq) (hI_ne : I ≠ ⊥) :
    NormedRing.HasBoundedLeftApproximateUnit ↥I ↔
      ∃ S W : Set X,
        S ⊂ Set.univ ∧ W ⊂ Set.univ ∧ IsClosed S ∧ ⇑φ '' S = S ∧
        Pairwise (fun i j : { m : ℕ // 1 ≤ m } ↦
          Disjoint (⇑(φ ^ (-(i.1 : ℤ))) '' W) (⇑(φ ^ (-(j.1 : ℤ))) '' W)) ∧
        (∀ k : ℤ, (⇑(φ ^ k) '' W) ∩ S = ∅) ∧
        ∀ n : ℕ, X_seq n = S ∪ ⋃ k ≥ n, ⇑(φ ^ (-(k : ℤ))) '' W := by
  constructor
  · intro hlau
    have ⟨hX, _⟩ := hI
    obtain ⟨hX0_ssub, h_iter⟩ :=
      ssubset_univ_and_iterate_image_compl_of_hasBoundedLeftApproximateUnit
        φ.isProperMap φ.surjective hI hI_ne hlau
    obtain ⟨-, hdiff⟩ :=
      diff_image_of_iterate_image_compl φ.isProperMap φ.surjective hI h_iter
    let S : Set X := ⋂ n : ℕ, X_seq n
    let W : Set X := X_seq 0 \ X_seq 1
    have hφS_sub : ⇑φ '' S ⊆ S := by
      rintro _ ⟨x, hx, rfl⟩
      rw [mem_iInter] at hx ⊢
      intro n
      exact hX.image_subset n ⟨x, hx (n + 1), rfl⟩
    have hφ_iter_S (m : ℕ) : ∀ y ∈ S, (⇑φ)^[m] y ∈ S := by
      induction m with
      | zero => intro y hy; exact hy
      | succ m ih => intro y hy; rw [Function.iterate_succ_apply']; exact hφS_sub ⟨_, ih y hy, rfl⟩
    have hφS : ⇑φ '' S = S := by
      refine subset_antisymm hφS_sub fun y hy ↦ ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
      by_contra hxS
      rw [mem_iInter, not_forall] at hxS
      obtain ⟨n₀, hn₀⟩ := hxS
      let m : ℕ := max n₀ 1
      have hxm : φ.symm y ∉ X_seq m := fun hm ↦ hn₀ (hX.antitone (le_max_left n₀ 1) hm)
      have hnot0 : (⇑φ)^[m] (φ.symm y) ∈ Set.univ \ X_seq 0 := by
        rw [← h_iter m]
        exact ⟨φ.symm y, ⟨mem_univ _, hxm⟩, rfl⟩
      have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel (le_max_right n₀ 1)).symm
      have hmemS : (⇑φ)^[m] (φ.symm y) ∈ S := by
        rw [hm_eq, Function.iterate_succ_apply, φ.apply_symm_apply]
        exact hφ_iter_S (m - 1) y hy
      exact hnot0.2 (iInter_subset X_seq 0 hmemS)
    have hW_layer (n : ℕ) : ⇑(φ ^ (-(n : ℤ))) '' W = X_seq n \ X_seq (n + 1) := by
      induction n with
      | zero => simp [W, homeomorph_coe_one]
      | succ n ih =>
        have hstep : ⇑(φ ^ (1 : ℤ)) '' (X_seq (n + 1) \ X_seq (n + 2)) =
            ⇑(φ ^ (-(n : ℤ))) '' W := by
          rw [zpow_one, hdiff n, ih]
        have himg := congrArg (fun A : Set X ↦ ⇑(φ ^ (-1 : ℤ)) '' A) hstep
        simpa only [← homeomorph_zpow_image_add, neg_add_cancel, zpow_zero, homeomorph_coe_one,
          image_id, show (-1 : ℤ) + -(n : ℤ) = -((n + 1 : ℕ) : ℤ) by push_cast; ring]
          using himg.symm
    have hdisj_nat {a b : ℕ} (hab : a < b) :
        Disjoint (X_seq a \ X_seq (a + 1)) (X_seq b \ X_seq (b + 1)) :=
      Set.disjoint_left.mpr fun x hxa hxb ↦ hxa.2 (hX.antitone (Nat.succ_le_of_lt hab) hxb.1)
    refine ⟨S, W, (iInter_subset X_seq 0).trans_ssubset hX0_ssub,
      sdiff_subset.trans_ssubset hX0_ssub, isClosed_iInter hX.isClosed, hφS, ?_, ?_, ?_⟩
    · intro i j hij
      rw [hW_layer i.1, hW_layer j.1]
      rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
      · exact hdisj_nat hlt
      · exact absurd (Subtype.ext heq) hij
      · exact (hdisj_nat hgt).symm
    · intro k
      have hWS0 : W ∩ S = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun x ⟨hxW, hxS⟩ ↦ hxW.2 (iInter_subset X_seq 1 hxS)
      rw [← homeomorph_zpow_image_invariant φ hφS k, ← image_inter (φ ^ k).injective, hWS0,
        image_empty]
    · intro n
      simp_rw [hW_layer]
      ext x
      constructor
      · intro hxn
        by_cases hxS : x ∈ S
        · exact Or.inl hxS
        · classical
          right
          have hex : ∃ m : ℕ, x ∉ X_seq m := by rwa [mem_iInter, not_forall] at hxS
          let m₀ : ℕ := Nat.find hex
          have hm₀ : x ∉ X_seq m₀ := Nat.find_spec hex
          have hlt : n < m₀ := by
            by_contra hle
            exact hm₀ (hX.antitone (not_lt.mp hle) hxn)
          refine mem_iUnion₂.mpr ⟨m₀ - 1, Nat.le_sub_one_of_lt hlt, ?_, ?_⟩
          · exact not_not.mp (Nat.find_min hex (Nat.sub_lt (Nat.zero_lt_of_lt hlt) zero_lt_one))
          · rwa [Nat.sub_add_cancel (Nat.one_le_of_lt hlt)]
      · rintro (hxS | hxU)
        · exact iInter_subset X_seq n hxS
        · obtain ⟨k, hkn, hxk, -⟩ := mem_iUnion₂.mp hxU
          exact hX.antitone hkn hxk
  · rintro ⟨S, W, -, -, -, hφS, -, -, hX_eq⟩
    refine (hasContractiveLeftApproximateUnit_of_iterate_image_compl φ.isProperMap hI
      fun n ↦ ?_).hasBoundedLeftApproximateUnit
    have hX_img : (⇑φ)^[n] '' X_seq n = X_seq 0 := by
      rw [← homeomorph_zpow_natCast_image, hX_eq n, hX_eq 0, image_union,
        homeomorph_zpow_image_invariant φ hφS (n : ℤ)]
      congr 1
      ext y
      simp only [mem_image, mem_iUnion, exists_prop, zero_le, true_and]
      constructor
      · rintro ⟨x, ⟨k, hkn, z, hzW, rfl⟩, rfl⟩
        refine ⟨k - n, z, hzW, ?_⟩
        have hexp : (n : ℤ) + -(k : ℤ) = -((k - n : ℕ) : ℤ) := by omega
        change (φ ^ (-((k - n : ℕ) : ℤ))) z = (φ ^ (n : ℤ) * φ ^ (-(k : ℤ))) z
        rw [← zpow_add, hexp]
      · rintro ⟨j, z, hzW, rfl⟩
        refine ⟨(φ ^ (-((n + j : ℕ) : ℤ))) z,
          ⟨n + j, Nat.le_add_right n j, z, hzW, rfl⟩, ?_⟩
        change (φ ^ (n : ℤ) * φ ^ (-((n + j : ℕ) : ℤ))) z = (φ ^ (-(j : ℤ))) z
        rw [← zpow_add, show (n : ℤ) + -((n + j : ℕ) : ℤ) = -(j : ℤ) by omega]
    rintro _ ⟨x, ⟨-, hxn⟩, rfl⟩
    refine ⟨mem_univ _, fun hx0 ↦ hxn ?_⟩
    rw [← hX_img] at hx0
    obtain ⟨x', hx'n, heq⟩ := hx0
    rwa [φ.injective.iterate n heq] at hx'n

end HomeomorphCharacterization

end SemicrossedProduct

end Papers.arxiv_2301_04380
