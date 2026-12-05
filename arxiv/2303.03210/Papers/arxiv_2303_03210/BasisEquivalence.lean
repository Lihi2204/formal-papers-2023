module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Gerdjikov, Nikolai Nikolov, "Some
   inequalities for norms in $\mathbb{R}^n$ and $\mathbb{C}^n$", arXiv:2303.03210 (v1),
   https://arxiv.org/abs/2303.03210v1, DOI: https://doi.org/10.1007/s00605-024-02004-7. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03210.InvertedTriangle

/-!
# Equivalence of Extremal Orthonormal Bases and Transfer of Inverted Triangle Inequalities

This module formalizes Section 5 (`\section{Equivalence of Bases}`) of
Stefan Gerdjikov and Nikolai Nikolov, *Some inequalities for norms in $\mathbb{R}^n$ and
$\mathbb{C}^n$* (`arXiv:2303.03210v1`), over any `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`):

1. **Inverted and hierarchical inverted triangle properties**: `IsInvTriangle` ($P_f(c)$),
   `IsHierInvTriangle` ($HP_f(c_1, \dots, c_n)$), and `IsIncreasingMaximalBasis` (characterizing
   nondecreasing rearrangements of $f$-maximal bases via `Fin.revPerm`).
2. **Extremal bases and $P_f$ / $HP_f$ bounds**: Every $f$-minimal and $f$-maximal basis satisfies
   $P_f(2^n - 1)$, reversing an $f$-maximal basis yields $HP_f(2^n - 1, 2^{n-1} - 1, \dots, 1)$,
   and $P_f$ / $HP_f$ relate via constant lifting and `0`-index specialization.
3. **Subspace-intersection comparison and quantitative equivalence**: Subspace intersection yields
   `f (b i) ≤ √(i + 1) * f (e i)` and `f (e i) ≤ c i * √(i + 1) * f (b i)`, implying indexwise and
   uniform $(2^n - 1)$ ratio bounds across all pairs of extremal bases on definite seminorms.
4. **Repaired transfer of $P_f$**: Pairwise difference orthogonality transfers $P_f(c_1)$ to
   $P_f(\alpha c^2 c_1^2)$ (`IsInvTriangle.transfer_of_inner_orthogonality`). The three-dimensional
   Householder counterexample refuting the unadjusted constant $\alpha c^2 c_1$ is formalized in
   `Papers.arxiv_2303_03210.TransferCounterexample`.

## Main declarations (in `namespace Papers.arxiv_2303_03210`)

* `IsInvTriangle` (`isInvTriangle_def`, `isInvTriangle_iff`, `isInvTriangle_iff_forall_inner_left`,
  `isInvTriangle_iff_forall_inner_right`, `IsInvTriangle.reindex`), `IsHierInvTriangle`
  (`isHierInvTriangle_def`, `isHierInvTriangle_iff`, `isHierInvTriangle_iff_forall_orth`), and
  `IsIncreasingMaximalBasis` (`isIncreasingMaximalBasis_def`, `isIncreasingMaximalBasis_iff`,
  `isIncreasingMaximalBasis_iff_reindex_revPerm`,
  `IsMaximalBasis.isIncreasingMaximalBasis_reindex_revPerm`).
* `IsMinimalBasis.isInvTriangle`, `IsMaximalBasis.isInvTriangle`,
  `IsIncreasingMaximalBasis.isInvTriangle`, `IsMaximalBasis.isHierInvTriangle_reindex_revPerm`,
  `IsIncreasingMaximalBasis.isHierInvTriangle`, `IsInvTriangle.isHierInvTriangle_const`,
  `IsHierInvTriangle.isInvTriangle_zero`.
* `IsMinimalBasis.apply_le_sqrt_mul_of_monotone`,
  `IsHierInvTriangle.apply_le_mul_sqrt_mul_of_monotone`,
  `IsMinimalBasis.div_bounds_of_isMinimalBasis`,
  `IsMinimalBasis.div_bounds_of_isIncreasingMaximalBasis`,
  `IsMinimalBasis.div_bounds_rev_of_isMaximalBasis`,
  `IsIncreasingMaximalBasis.div_bounds_of_isIncreasingMaximalBasis`,
  `IsMaximalBasis.div_bounds_rev_of_isMaximalBasis`, `sqrt_mul_two_pow_sub_one_le`,
  `IsMinimalBasis.uniform_div_bounds_of_isMinimalBasis`,
  `IsMinimalBasis.uniform_div_bounds_of_isIncreasingMaximalBasis`,
  `IsIncreasingMaximalBasis.uniform_div_bounds_of_isIncreasingMaximalBasis`,
  `IsMaximalBasis.uniform_div_bounds_of_isMaximalBasis`.
* `IsInvTriangle.transfer_of_inner_orthogonality`.

## Source correspondence

* `main.tex` (`\label{sec:comparison}`, lines 558–691; lines 102,
  189–190): Definition of $P_f$ and $HP_f$ (lines 559–574), Remark on extremal bases (lines
  575–581), `\label{bases_equivalence}` (lines 582–626), Corollary and uniform comparability
  (lines 102, 189–190, 627–638), and Transfer Proposition (lines 640–691).

## Formalization Notes

In `main.tex` (`arXiv:2303.03210v1`, lines 640–691), the unlabeled
transfer proposition writes $H_f$ for $P_f$ and states the transferred constant $\alpha c^2 c_1$.
At lines 661–662 of the proof, substituting
$c_1 f(e_i) \ge \sum_{j=1}^n |\langle e_i, b_j \rangle| f(b_j)$ into $c_1 f(e_i) / (c c_1)$ omits
one factor of $c_1$ in the denominator; retaining that factor yields $\alpha c^2 c_1^2$
(`Papers.arxiv_2303_03210.IsInvTriangle.transfer_of_inner_orthogonality`). The counterexample
refuting $P_f(\alpha c^2 c_1)$ on `EuclideanSpace 𝕜 (Fin 3)` is formalized in
`Papers.arxiv_2303_03210.TransferCounterexample` (`README.md#formalization-notes`).
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2303_03210

section GeneralTheory

variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

private lemma inner_sum_smul {n : ℕ} (e : OrthonormalBasis (Fin n) 𝕜 V) (s : Finset (Fin n))
    (β : Fin n → 𝕜) (i : Fin n) :
    ⟪e i, ∑ j ∈ s, β j • e j⟫_𝕜 = if i ∈ s then β i else 0 := by
  rw [inner_sum]; simp [inner_smul_right, orthonormal_iff_ite.mp e.orthonormal]

private lemma reindex_revPerm_revPerm {n : ℕ} (b : OrthonormalBasis (Fin n) 𝕜 V) :
    (b.reindex Fin.revPerm).reindex Fin.revPerm = b :=
  DFunLike.ext _ _ fun i ↦ by simp [OrthonormalBasis.reindex_apply]

/-! ### 1. Inverted triangle properties and increasing-order maximal bases -/

/-- An orthonormal basis `e : OrthonormalBasis (Fin n) 𝕜 V` satisfies the *inverted triangle
property* $P_f(c)$ for a `𝕜`-seminorm `f` and constant `c : ℝ` if `0 ≤ c` and
`∑ i, ‖β i‖ * f (e i) ≤ c * f (∑ i, β i • e i)` for all `β : Fin n → 𝕜`. -/
def IsInvTriangle {n : ℕ} (e : OrthonormalBasis (Fin n) 𝕜 V) (f : Seminorm 𝕜 V) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ β : Fin n → 𝕜, ∑ i : Fin n, ‖β i‖ * f (e i) ≤ c * f (∑ i : Fin n, β i • e i)

/-- Propositional unfolding equation for `IsInvTriangle`. -/
theorem isInvTriangle_def {n : ℕ} (e : OrthonormalBasis (Fin n) 𝕜 V) (f : Seminorm 𝕜 V) (c : ℝ) :
    IsInvTriangle e f c =
      (0 ≤ c ∧ ∀ β : Fin n → 𝕜, ∑ i, ‖β i‖ * f (e i) ≤ c * f (∑ i, β i • e i)) := by rfl

/-- Characterization of `IsInvTriangle`. -/
@[simp, grind =]
theorem isInvTriangle_iff {n : ℕ} (e : OrthonormalBasis (Fin n) 𝕜 V) (f : Seminorm 𝕜 V) (c : ℝ) :
    IsInvTriangle e f c ↔
      0 ≤ c ∧ ∀ β : Fin n → 𝕜, ∑ i, ‖β i‖ * f (e i) ≤ c * f (∑ i, β i • e i) := by rfl

/-- Characterization of `IsInvTriangle` via left inner-product coordinates. -/
theorem isInvTriangle_iff_forall_inner_left {n : ℕ} (e : OrthonormalBasis (Fin n) 𝕜 V)
    (f : Seminorm 𝕜 V) (c : ℝ) :
    IsInvTriangle e f c ↔ 0 ≤ c ∧ ∀ v : V, ∑ i : Fin n, ‖⟪e i, v⟫_𝕜‖ * f (e i) ≤ c * f v := by
  rw [isInvTriangle_iff]
  refine and_congr_right' ⟨fun h v ↦ ?_, fun h β ↦ ?_⟩
  · simpa only [e.sum_repr' v] using h fun i ↦ ⟪e i, v⟫_𝕜
  · simpa only [inner_sum_smul, Finset.mem_univ, ↓reduceIte] using h (∑ j : Fin n, β j • e j)

/-- Characterization of `IsInvTriangle` via right inner-product coordinates. -/
theorem isInvTriangle_iff_forall_inner_right {n : ℕ} (e : OrthonormalBasis (Fin n) 𝕜 V)
    (f : Seminorm 𝕜 V) (c : ℝ) :
    IsInvTriangle e f c ↔ 0 ≤ c ∧ ∀ v : V, ∑ i : Fin n, ‖⟪v, e i⟫_𝕜‖ * f (e i) ≤ c * f v := by
  simp_rw [isInvTriangle_iff_forall_inner_left, norm_inner_symm _ (e _)]

/-- Reindexing an orthonormal basis by any permutation of `Fin n` preserves `IsInvTriangle`. -/
theorem IsInvTriangle.reindex {n : ℕ} {e : OrthonormalBasis (Fin n) 𝕜 V} {f : Seminorm 𝕜 V}
    {c : ℝ} (he : IsInvTriangle e f c) (σ : Equiv.Perm (Fin n)) :
    IsInvTriangle (e.reindex σ) f c := by
  rw [isInvTriangle_iff_forall_inner_left] at he ⊢
  refine ⟨he.1, fun v ↦ ?_⟩
  have hsum : ∑ i : Fin n, ‖⟪(e.reindex σ) i, v⟫_𝕜‖ * f ((e.reindex σ) i) =
      ∑ i : Fin n, ‖⟪e i, v⟫_𝕜‖ * f (e i) := by
    simp only [OrthonormalBasis.reindex_apply]
    exact Equiv.sum_comp σ.symm fun j ↦ ‖⟪e j, v⟫_𝕜‖ * f (e j)
  exact hsum ▸ he.2 v

/-- An orthonormal basis `e : OrthonormalBasis (Fin n) 𝕜 V` satisfies the *hierarchical inverted
triangle property* $HP_f(c_1, \dots, c_n)$ for `f` and `c : Fin n → ℝ` if `∀ i, 0 ≤ c i` and
`∑ j ∈ Finset.Ici i, ‖β j‖ * f (e j) ≤ c i * f (∑ j ∈ Finset.Ici i, β j • e j)`. -/
def IsHierInvTriangle {n : ℕ} (e : OrthonormalBasis (Fin n) 𝕜 V) (f : Seminorm 𝕜 V)
    (c : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, 0 ≤ c i) ∧ ∀ (i : Fin n) (β : Fin n → 𝕜),
    ∑ j ∈ Finset.Ici i, ‖β j‖ * f (e j) ≤ c i * f (∑ j ∈ Finset.Ici i, β j • e j)

/-- Propositional unfolding equation for `IsHierInvTriangle`. -/
theorem isHierInvTriangle_def {n : ℕ} (e : OrthonormalBasis (Fin n) 𝕜 V) (f : Seminorm 𝕜 V)
    (c : Fin n → ℝ) :
    IsHierInvTriangle e f c =
      ((∀ i : Fin n, 0 ≤ c i) ∧ ∀ (i : Fin n) (β : Fin n → 𝕜),
        ∑ j ∈ Finset.Ici i, ‖β j‖ * f (e j) ≤ c i * f (∑ j ∈ Finset.Ici i, β j • e j)) := by rfl

/-- Characterization of `IsHierInvTriangle`. -/
@[simp, grind =]
theorem isHierInvTriangle_iff {n : ℕ} (e : OrthonormalBasis (Fin n) 𝕜 V) (f : Seminorm 𝕜 V)
    (c : Fin n → ℝ) :
    IsHierInvTriangle e f c ↔
      (∀ i : Fin n, 0 ≤ c i) ∧ ∀ (i : Fin n) (β : Fin n → 𝕜),
        ∑ j ∈ Finset.Ici i, ‖β j‖ * f (e j) ≤ c i * f (∑ j ∈ Finset.Ici i, β j • e j) := by rfl

/-- Characterization of `IsHierInvTriangle` via prefix-orthogonal vectors. -/
theorem isHierInvTriangle_iff_forall_orth {n : ℕ} (e : OrthonormalBasis (Fin n) 𝕜 V)
    (f : Seminorm 𝕜 V) (c : Fin n → ℝ) :
    IsHierInvTriangle e f c ↔
      (∀ i : Fin n, 0 ≤ c i) ∧ ∀ (i : Fin n) (v : V), (∀ k < i, ⟪e k, v⟫_𝕜 = 0) →
        ∑ j : Fin n, ‖⟪e j, v⟫_𝕜‖ * f (e j) ≤ c i * f v := by
  rw [isHierInvTriangle_iff]
  refine and_congr_right' ⟨fun h i v horth ↦ ?_, fun h i β ↦ ?_⟩
  · have hv_eq : ∑ j ∈ Finset.Ici i, ⟪e j, v⟫_𝕜 • e j = v := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).trans (e.sum_repr' v)
      rw [horth j (not_le.mp (by simpa only [Finset.mem_Ici] using hj)), zero_smul]
    have hsum_eq : ∑ j ∈ Finset.Ici i, ‖⟪e j, v⟫_𝕜‖ * f (e j) =
        ∑ j : Fin n, ‖⟪e j, v⟫_𝕜‖ * f (e j) := by
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      rw [horth j (not_le.mp (by simpa only [Finset.mem_Ici] using hj)), norm_zero, zero_mul]
    exact hsum_eq.symm.trans_le ((h i fun j ↦ ⟪e j, v⟫_𝕜).trans_eq (by rw [hv_eq]))
  · let v : V := ∑ j ∈ Finset.Ici i, β j • e j
    have horth : ∀ k < i, ⟪e k, v⟫_𝕜 = 0 := fun k hk ↦ by
      have hk_not : k ∉ Finset.Ici i := by simp [hk.not_ge]
      simp only [v, inner_sum_smul, hk_not, ↓reduceIte]
    have hsum : ∑ j : Fin n, ‖⟪e j, v⟫_𝕜‖ * f (e j) = ∑ j ∈ Finset.Ici i, ‖β j‖ * f (e j) := by
      refine ((Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm).trans
        (Finset.sum_congr rfl fun j hj ↦ ?_) <;> simp [v, inner_sum_smul, hj]
    exact hsum ▸ h i v horth

/-- An orthonormal basis `e : OrthonormalBasis (Fin n) 𝕜 V` is an *increasing $f$-maximal basis*
if `f ∘ e` is nondecreasing and `e` is a permutation reindexing of an $f$-maximal basis. -/
def IsIncreasingMaximalBasis {n : ℕ} (e : OrthonormalBasis (Fin n) 𝕜 V) (f : Seminorm 𝕜 V) : Prop :=
  Monotone (f ∘ e) ∧ ∃ σ : Equiv.Perm (Fin n), IsMaximalBasis (e.reindex σ) f

/-- Propositional unfolding equation for `IsIncreasingMaximalBasis`. -/
theorem isIncreasingMaximalBasis_def {n : ℕ} (e : OrthonormalBasis (Fin n) 𝕜 V)
    (f : Seminorm 𝕜 V) :
    IsIncreasingMaximalBasis e f =
      (Monotone (f ∘ e) ∧ ∃ σ : Equiv.Perm (Fin n), IsMaximalBasis (e.reindex σ) f) := by rfl

/-- Characterization of `IsIncreasingMaximalBasis`. -/
@[simp, grind =]
theorem isIncreasingMaximalBasis_iff {n : ℕ} (e : OrthonormalBasis (Fin n) 𝕜 V)
    (f : Seminorm 𝕜 V) :
    IsIncreasingMaximalBasis e f ↔
      Monotone (f ∘ e) ∧ ∃ σ : Equiv.Perm (Fin n), IsMaximalBasis (e.reindex σ) f := by rfl

private lemma le_of_antitone_comp_perm {α : Type*} [LinearOrder α] {n : ℕ}
    {g : Fin n → α} (hg : Antitone g) {τ : Equiv.Perm (Fin n)} (hτ : Antitone (g ∘ τ))
    (i : Fin n) : g i ≤ g (τ i) := by
  by_contra! hlt
  let S : Finset (Fin n) := Finset.univ.filter fun k ↦ g i ≤ g k
  let T : Finset (Fin n) := Finset.univ.filter fun k ↦ g i ≤ g (τ k)
  have hmap : T.map τ.toEmbedding = S := by
    ext m; simp only [S, T, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply]
    exact ⟨fun ⟨k, hk, hkm⟩ ↦ hkm ▸ hk,
      fun hm ↦ ⟨τ.symm m, by simpa using hm, τ.apply_symm_apply m⟩⟩
  have hcard_eq : T.card = S.card := by rw [← hmap, Finset.card_map]
  have hsubT : T ⊆ Finset.Iio i := fun k hk ↦ Finset.mem_Iio.mpr <| not_le.mp fun hik ↦
    (lt_of_le_of_lt (Finset.mem_filter.mp hk).2 ((hτ hik).trans_lt hlt)).false
  have hsubS : Finset.Iic i ⊆ S := fun k hk ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ k, hg (Finset.mem_Iic.mp hk)⟩
  have hlt_card : (Finset.Iio i).card < (Finset.Iic i).card :=
    Finset.card_lt_card ⟨Finset.Iio_subset_Iic_self, fun h ↦
      (Finset.mem_Iio.mp (h (Finset.mem_Iic.mpr le_rfl))).false⟩
  have h1 := Finset.card_le_card hsubT
  have h2 := Finset.card_le_card hsubS
  omega

private lemma eq_of_antitone_perm {α : Type*} [LinearOrder α] {n : ℕ}
    {g : Fin n → α} (hg : Antitone g) {τ : Equiv.Perm (Fin n)} (hτ : Antitone (g ∘ τ))
    (i : Fin n) : g (τ i) = g i := by
  refine le_antisymm ?_ (le_of_antitone_comp_perm hg hτ i)
  have hg' : Antitone ((g ∘ τ) ∘ τ.symm) := by convert hg using 1; ext k; simp
  simpa using le_of_antitone_comp_perm hτ hg' i

/-- `e` is an increasing $f$-maximal basis iff `e.reindex Fin.revPerm` is $f$-maximal. -/
theorem isIncreasingMaximalBasis_iff_reindex_revPerm {n : ℕ} (e : OrthonormalBasis (Fin n) 𝕜 V)
    (f : Seminorm 𝕜 V) :
    IsIncreasingMaximalBasis e f ↔ IsMaximalBasis (e.reindex Fin.revPerm) f := by
  rw [isIncreasingMaximalBasis_iff]
  constructor
  · rintro ⟨hmono, σ, hmax⟩
    let τ : Equiv.Perm (Fin n) := Fin.revPerm.trans σ
    have hanti_rev : Antitone ((f ∘ e.reindex σ) ∘ τ) := fun i j hij ↦ by
      simp only [Function.comp_apply, OrthonormalBasis.reindex_apply, τ, Equiv.trans_apply,
        Equiv.symm_apply_apply, Fin.revPerm_apply]
      exact hmono (Fin.rev_le_rev.mpr hij)
    have hreidx : (e.reindex σ).reindex τ.symm = e.reindex Fin.revPerm :=
      DFunLike.ext _ _ fun i ↦ by simp [τ, OrthonormalBasis.reindex_apply]
    exact hreidx ▸ hmax.reindex_of_seminorm_eq (eq_of_antitone_perm hmax.antitone hanti_rev)
  · intro hrev
    refine ⟨fun i j hij ↦ ?_, Fin.revPerm, hrev⟩
    simpa only [Function.comp_apply, OrthonormalBasis.reindex_apply, Fin.revPerm_symm,
      Fin.revPerm_apply, Fin.rev_rev] using hrev.antitone (Fin.rev_le_rev.mpr hij)

/-- Reversing an $f$-maximal basis via `Fin.revPerm` yields an increasing $f$-maximal basis. -/
theorem IsMaximalBasis.isIncreasingMaximalBasis_reindex_revPerm {n : ℕ}
    {b : OrthonormalBasis (Fin n) 𝕜 V} {f : Seminorm 𝕜 V} (hb : IsMaximalBasis b f) :
    IsIncreasingMaximalBasis (b.reindex Fin.revPerm) f :=
  (isIncreasingMaximalBasis_iff_reindex_revPerm (b.reindex Fin.revPerm) f).mpr
    ((reindex_revPerm_revPerm b).symm ▸ hb)

/-! ### 2. Realization of $P_f$ and $HP_f$ on extremal bases -/

private lemma two_pow_sub_one_nonneg (m : ℕ) : (0 : ℝ) ≤ 2 ^ m - 1 := by
  have h1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num); linarith

/-- Every $f$-minimal orthonormal basis indexed by `Fin n` satisfies $P_f(2^n - 1)$. -/
theorem IsMinimalBasis.isInvTriangle {n : ℕ} {b : OrthonormalBasis (Fin n) 𝕜 V}
    {f : Seminorm 𝕜 V} (hb : IsMinimalBasis b f) : IsInvTriangle b f (2 ^ n - 1) :=
  (isInvTriangle_iff_forall_inner_left b f _).mpr
    ⟨two_pow_sub_one_nonneg n, hb.sum_norm_inner_left_mul_le⟩

/-- Every $f$-maximal orthonormal basis indexed by `Fin n` satisfies $P_f(2^n - 1)$. -/
theorem IsMaximalBasis.isInvTriangle {n : ℕ} {b : OrthonormalBasis (Fin n) 𝕜 V}
    {f : Seminorm 𝕜 V} (hb : IsMaximalBasis b f) : IsInvTriangle b f (2 ^ n - 1) :=
  (isInvTriangle_iff_forall_inner_left b f _).mpr
    ⟨two_pow_sub_one_nonneg n, hb.sum_norm_inner_left_mul_le⟩

/-- Every increasing $f$-maximal orthonormal basis indexed by `Fin n` satisfies $P_f(2^n - 1)$. -/
theorem IsIncreasingMaximalBasis.isInvTriangle {n : ℕ} {e : OrthonormalBasis (Fin n) 𝕜 V}
    {f : Seminorm 𝕜 V} (he : IsIncreasingMaximalBasis e f) : IsInvTriangle e f (2 ^ n - 1) :=
  reindex_revPerm_revPerm e ▸
    ((isIncreasingMaximalBasis_iff_reindex_revPerm e f).mp he).isInvTriangle.reindex Fin.revPerm

/-- Reversing an $f$-maximal orthonormal basis `b` via `Fin.revPerm` yields $HP_f$ with constants
`i ↦ 2 ^ (n - i.1) - 1`. -/
theorem IsMaximalBasis.isHierInvTriangle_reindex_revPerm {n : ℕ}
    {b : OrthonormalBasis (Fin n) 𝕜 V} {f : Seminorm 𝕜 V} (hb : IsMaximalBasis b f) :
    IsHierInvTriangle (b.reindex Fin.revPerm) f (fun i : Fin n ↦ 2 ^ (n - i.1) - 1) := by
  refine ⟨fun i ↦ two_pow_sub_one_nonneg (n - i.1), fun i β ↦ ?_⟩
  let φ : Fin (n - i.1) ↪o Fin n := Fin.castLEOrderEmb (Nat.sub_le n i.1)
  let W := Submodule.span 𝕜 (Set.range (b ∘ φ))
  have hmem_elem : ∀ j ∈ Finset.Ici i, (b.reindex Fin.revPerm) j ∈ W := fun j hj ↦ by
    have hij : i.1 ≤ j.1 := Fin.le_def.mp (Finset.mem_Ici.mp hj)
    let k : Fin (n - i.1) := ⟨j.rev.1, by rw [Fin.val_rev]; omega⟩
    have hjk : (b.reindex Fin.revPerm) j = b (φ k) := by
      simp only [OrthonormalBasis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply]
      exact congrArg b (Fin.ext (by simp [φ, k]))
    exact hjk ▸ Submodule.subset_span (Set.mem_range_self k)
  let w : W := ⟨∑ j ∈ Finset.Ici i, β j • (b.reindex Fin.revPerm) j,
    Submodule.sum_mem W fun j hj ↦ Submodule.smul_mem W (β j) (hmem_elem j hj)⟩
  have hsub := (hb.subbasis φ).sum_norm_inner_left_mul_le w
  have hinner_k : ∀ k : Fin (n - i.1),
      ⟪Papers.arxiv_2303_03210.subbasis b φ k, w⟫_𝕜 = β (φ k).rev := fun k ↦ by
    have hk_mem : (φ k).rev ∈ Finset.Ici i := by
      rw [Finset.mem_Ici, Fin.le_def, Fin.val_rev]
      have hk_lt : (φ k).1 < n - i.1 := by simp [φ]
      omega
    change ⟪(Papers.arxiv_2303_03210.subbasis b φ k : V),
      ∑ j ∈ Finset.Ici i, β j • (b.reindex Fin.revPerm) j⟫_𝕜 = β (φ k).rev
    rw [coe_subbasis_apply, inner_sum]
    have hterm : ∀ j ∈ Finset.Ici i, ⟪b (φ k), β j • (b.reindex Fin.revPerm) j⟫_𝕜 =
        if j = (φ k).rev then β j else 0 := fun j _ ↦ by
      simp only [OrthonormalBasis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply,
        inner_smul_right]
      by_cases h : φ k = j.rev
      · have hj_eq : j = (φ k).rev := by rw [h, Fin.rev_rev]
        subst hj_eq
        simp only [↓reduceIte, Fin.rev_rev, OrthonormalBasis.inner_eq_one, mul_one]
      · have hj_ne : j ≠ (φ k).rev := fun h' ↦ h (by rw [h', Fin.rev_rev])
        simp only [hj_ne, ↓reduceIte, b.inner_eq_zero h, mul_zero]
    rw [Finset.sum_congr rfl hterm]; simp [hk_mem]
  have hsum_eq : ∑ j ∈ Finset.Ici i, ‖β j‖ * f ((b.reindex Fin.revPerm) j) =
      ∑ k : Fin (n - i.1), ‖⟪Papers.arxiv_2303_03210.subbasis b φ k, w⟫_𝕜‖ *
        (f.comp W.subtype) (Papers.arxiv_2303_03210.subbasis b φ k) := by
    symm
    refine Finset.sum_nbij (fun k : Fin (n - i.1) ↦ (φ k).rev) ?_ ?_ ?_ ?_
    · intro k _; rw [Finset.mem_Ici, Fin.le_def, Fin.val_rev]
      have hk_lt : (φ k).1 < n - i.1 := by simp [φ]
      omega
    · exact fun _ _ _ _ h ↦ φ.injective (Fin.rev_injective h)
    · intro j hj
      have hij : i.1 ≤ j.1 := Fin.le_def.mp (Finset.mem_Ici.mp hj)
      refine ⟨⟨j.rev.1, by rw [Fin.val_rev]; omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
      simp only [φ, Fin.coe_castLEOrderEmb, Fin.val_castLE, Fin.val_rev]; omega
    · intro k _; simp [hinner_k k, OrthonormalBasis.reindex_apply, coe_subbasis_apply]
  rw [hsum_eq]
  simpa only [Seminorm.comp_apply, Submodule.coe_subtype] using hsub

/-- Every increasing $f$-maximal orthonormal basis satisfies $HP_f$ with constants
`i ↦ 2 ^ (n - i.1) - 1`. -/
theorem IsIncreasingMaximalBasis.isHierInvTriangle {n : ℕ} {e : OrthonormalBasis (Fin n) 𝕜 V}
    {f : Seminorm 𝕜 V} (he : IsIncreasingMaximalBasis e f) :
    IsHierInvTriangle e f (fun i : Fin n ↦ 2 ^ (n - i.1) - 1) :=
  reindex_revPerm_revPerm e ▸
    ((isIncreasingMaximalBasis_iff_reindex_revPerm e f).mp he).isHierInvTriangle_reindex_revPerm

/-- Any orthonormal basis satisfying $P_f(c)$ satisfies $HP_f(c, \dots, c)$. -/
theorem IsInvTriangle.isHierInvTriangle_const {n : ℕ} {e : OrthonormalBasis (Fin n) 𝕜 V}
    {f : Seminorm 𝕜 V} {c : ℝ} (he : IsInvTriangle e f c) :
    IsHierInvTriangle e f (fun _ ↦ c) := by
  rw [isInvTriangle_iff] at he
  refine ⟨fun _ ↦ he.1, fun i β ↦ ?_⟩
  let β' : Fin n → 𝕜 := fun j ↦ if i ≤ j then β j else 0
  have h1 : ∑ j ∈ Finset.Ici i, ‖β j‖ * f (e j) = ∑ j : Fin n, ‖β' j‖ * f (e j) :=
    (Finset.sum_congr rfl fun j hj ↦ by simp [β', Finset.mem_Ici.mp hj]).trans
      (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
        simp [β', show ¬ i ≤ j from fun h ↦ hj (Finset.mem_Ici.mpr h)])
  have h2 : ∑ j ∈ Finset.Ici i, β j • e j = ∑ j : Fin n, β' j • e j :=
    (Finset.sum_congr rfl fun j hj ↦ by simp [β', Finset.mem_Ici.mp hj]).trans
      (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
        simp [β', show ¬ i ≤ j from fun h ↦ hj (Finset.mem_Ici.mpr h)])
  exact h1 ▸ h2 ▸ he.2 β'

/-- Any `Fin (n + 1)`-indexed orthonormal basis satisfying $HP_f(c)$ satisfies $P_f(c_0)$. -/
theorem IsHierInvTriangle.isInvTriangle_zero {n : ℕ} {e : OrthonormalBasis (Fin (n + 1)) 𝕜 V}
    {f : Seminorm 𝕜 V} {c : Fin (n + 1) → ℝ} (he : IsHierInvTriangle e f c) :
    IsInvTriangle e f (c 0) := by
  rw [isHierInvTriangle_iff] at he
  have hIci : Finset.Ici (0 : Fin (n + 1)) = Finset.univ := by ext j; simp
  exact ⟨he.1 0, fun β ↦ by simpa only [hIci] using he.2 0 β⟩

/-! ### 3. Subspace-intersection comparison and quantitative equivalence of bases -/

private lemma exists_unit_orth_gt_and_lt {n : ℕ}
    (e b : OrthonormalBasis (Fin n) 𝕜 V) (i : Fin n) :
    ∃ v : V, ‖v‖ = 1 ∧ (∀ j : Fin n, i < j → ⟪e j, v⟫_𝕜 = 0) ∧
      (∀ k : Fin n, k < i → ⟪b k, v⟫_𝕜 = 0) := by
  let S : (Fin (i.1 + 1) → 𝕜) →ₗ[𝕜] V :=
    ∑ j : Fin (i.1 + 1), (LinearMap.proj j).smulRight (e ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩)
  let T : (Fin (i.1 + 1) → 𝕜) →ₗ[𝕜] (Fin i.1 → 𝕜) :=
    LinearMap.pi fun k : Fin i.1 ↦ (innerSL 𝕜 (b ⟨k.1, k.2.trans i.2⟩)).toLinearMap.comp S
  have hker_ne : LinearMap.ker T ≠ ⊥ := by
    intro hbot
    have hrk := LinearMap.finrank_range_add_finrank_ker T
    have hdom : Module.finrank 𝕜 (Fin (i.1 + 1) → 𝕜) = i.1 + 1 := Module.finrank_fin_fun 𝕜
    have hcod : Module.finrank 𝕜 (LinearMap.range T) ≤ i.1 :=
      (Submodule.finrank_le (LinearMap.range T)).trans_eq (Module.finrank_fin_fun 𝕜)
    rw [hbot, hdom] at hrk; simp only [finrank_bot, add_zero] at hrk; omega
  obtain ⟨α, hα_ker, hα_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let w : V := S α
  have hw_eq : w = ∑ j : Fin (i.1 + 1), α j • e ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩ := by simp [w, S]
  have hw_ne : w ≠ 0 := by
    intro hw0; apply hα_ne; ext j₀
    have hinner : ⟪e ⟨j₀.1, Nat.lt_of_lt_of_le j₀.2 i.2⟩, w⟫_𝕜 = α j₀ := by
      rw [hw_eq, inner_sum]
      have hterm : ∀ j : Fin (i.1 + 1),
          ⟪e ⟨j₀.1, Nat.lt_of_lt_of_le j₀.2 i.2⟩,
            α j • e ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩⟫_𝕜 = if j = j₀ then α j else 0 := fun j ↦ by
        rw [inner_smul_right]
        by_cases hj : j = j₀
        · subst hj; simp
        · have hne : (⟨j₀.1, Nat.lt_of_lt_of_le j₀.2 i.2⟩ : Fin n) ≠
              ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩ :=
            fun heq ↦ hj (Fin.ext (congrArg Fin.val heq).symm)
          simp [e.inner_eq_zero hne, hj]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j]; simp
    simpa [hw0] using hinner.symm
  refine ⟨(‖w‖ : 𝕜)⁻¹ • w, ?_, fun j hj ↦ ?_, fun k hk ↦ ?_⟩
  · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
  · have hew : ⟪e j, w⟫_𝕜 = 0 := by
      rw [hw_eq, inner_sum]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hne : j ≠ ⟨m.1, Nat.lt_of_lt_of_le m.2 i.2⟩ := fun heq ↦ by
        have hval : j.1 = m.1 := congrArg Fin.val heq
        have hj_gt : i.1 < j.1 := Fin.lt_def.mp hj
        have hm_lt : m.1 < i.1 + 1 := m.2
        omega
      rw [inner_smul_right, e.inner_eq_zero hne, mul_zero]
    simp [inner_smul_right, hew]
  · have hT : T α ⟨k.1, hk⟩ = 0 := by rw [LinearMap.mem_ker.mp hα_ker]; rfl
    have hbw : ⟪b k, w⟫_𝕜 = 0 := by simpa [T, w] using hT
    simp [inner_smul_right, hbw]

private lemma seminorm_le_sqrt_mul_of_orth_gt {n : ℕ} (e : OrthonormalBasis (Fin n) 𝕜 V)
    {f : Seminorm 𝕜 V} (he_mono : Monotone (f ∘ e)) (i : Fin n) {v : V} (hv_norm : ‖v‖ = 1)
    (hv_orth : ∀ j : Fin n, i < j → ⟪e j, v⟫_𝕜 = 0) :
    f v ≤ Real.sqrt (i.1 + 1) * f (e i) := by
  have hsum_restrict : ∑ j : Fin n, ‖⟪e j, v⟫_𝕜‖ * f (e j) =
      ∑ j ∈ Finset.Iic i, ‖⟪e j, v⟫_𝕜‖ * f (e j) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
    rw [hv_orth j (not_le.mp (by simpa only [Finset.mem_Iic] using hj)), norm_zero, zero_mul]
  have hmono_sum : ∑ j ∈ Finset.Iic i, ‖⟪e j, v⟫_𝕜‖ * f (e j) ≤
      (∑ j ∈ Finset.Iic i, ‖⟪e j, v⟫_𝕜‖) * f (e i) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj ↦
      mul_le_mul_of_nonneg_left (he_mono (Finset.mem_Iic.mp hj)) (norm_nonneg _)
  have hcs_sq : (∑ j ∈ Finset.Iic i, ‖⟪e j, v⟫_𝕜‖) ^ 2 ≤ (i.1 : ℝ) + 1 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Iic i)
      (fun _ ↦ (1 : ℝ)) (fun j ↦ ‖⟪e j, v⟫_𝕜‖)
    have hcard : ∑ _ ∈ Finset.Iic i, (1 : ℝ) ^ 2 = (i.1 : ℝ) + 1 := by simp [Fin.card_Iic]
    have hsq_le : ∑ j ∈ Finset.Iic i, ‖⟪e j, v⟫_𝕜‖ ^ 2 ≤ 1 :=
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans
        (by rw [e.sum_sq_norm_inner_right, hv_norm, one_pow])
    simp only [one_mul] at hcs; rw [hcard] at hcs
    exact hcs.trans (mul_le_of_le_one_right (by positivity) hsq_le)
  exact (seminorm_le_sum_norm_inner_left_mul e f v).trans <| hsum_restrict.trans_le <|
    hmono_sum.trans <| mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le hcs_sq)
      (apply_nonneg f (e i))

/-- If `b` is $f$-minimal and `Monotone (f ∘ e)`, then `f (b i) ≤ √(i + 1) * f (e i)`. -/
theorem IsMinimalBasis.apply_le_sqrt_mul_of_monotone {n : ℕ}
    {b e : OrthonormalBasis (Fin n) 𝕜 V} {f : Seminorm 𝕜 V} (hb : IsMinimalBasis b f)
    (he_mono : Monotone (f ∘ e)) (i : Fin n) :
    f (b i) ≤ Real.sqrt (i.1 + 1) * f (e i) := by
  obtain ⟨v, hv_norm, hv_e, hv_b⟩ := exists_unit_orth_gt_and_lt e b i
  exact ((isMinimalBasis_iff b f).mp hb i v hv_norm hv_b).trans
    (seminorm_le_sqrt_mul_of_orth_gt e he_mono i hv_norm hv_e)

/-- If `b` and `e` are in nondecreasing `f`-order and `e` satisfies $HP_f(c)$, then
`f (e i) ≤ c i * √(i + 1) * f (b i)`. -/
theorem IsHierInvTriangle.apply_le_mul_sqrt_mul_of_monotone {n : ℕ}
    {b e : OrthonormalBasis (Fin n) 𝕜 V} {f : Seminorm 𝕜 V} {c : Fin n → ℝ}
    (he : IsHierInvTriangle e f c) (hb_mono : Monotone (f ∘ b)) (he_mono : Monotone (f ∘ e))
    (i : Fin n) :
    f (e i) ≤ c i * Real.sqrt (i.1 + 1) * f (b i) := by
  obtain ⟨v, hv_norm, hv_b, hv_e⟩ := exists_unit_orth_gt_and_lt b e i
  have hfv_le := seminorm_le_sqrt_mul_of_orth_gt b hb_mono i hv_norm hv_b
  have hone_le_sum : (1 : ℝ) ≤ ∑ j : Fin n, ‖⟪e j, v⟫_𝕜‖ := by
    rw [show (1 : ℝ) = ‖v‖ ^ 2 by rw [hv_norm, one_pow], ← e.sum_sq_norm_inner_right v]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hle1 : ‖⟪e j, v⟫_𝕜‖ ≤ 1 := by simpa [hv_norm] using norm_inner_le_norm (e j) v
    nlinarith [norm_nonneg ⟪e j, v⟫_𝕜]
  obtain ⟨hc_nonneg, he_orth⟩ := (isHierInvTriangle_iff_forall_orth e f c).mp he
  have hfei_le : f (e i) ≤ c i * f v :=
    (le_mul_of_one_le_left (apply_nonneg f (e i)) hone_le_sum).trans <|
      (Finset.sum_mul _ _ _).trans_le <| (Finset.sum_le_sum fun j _ ↦ by
        rcases lt_or_ge j i with hj | hj
        · simp [hv_e j hj]
        · exact mul_le_mul_of_nonneg_left (he_mono hj) (norm_nonneg _)).trans <|
      he_orth i v hv_e
  exact hfei_le.trans
    ((mul_le_mul_of_nonneg_left hfv_le (hc_nonneg i)).trans_eq (mul_assoc _ _ _).symm)

/-! ### 4. Ratio bounds for extremal bases and uniform $(2^n - 1)$ comparability -/

private lemma div_bounds_of_cross_le {x y A B : ℝ} (hy : 0 < y) (hB : 0 < B)
    (hxy : x ≤ A * y) (hyx : y ≤ B * x) : B⁻¹ ≤ x / y ∧ x / y ≤ A := by
  refine ⟨?_, (div_le_iff₀ hy).mpr hxy⟩
  rw [inv_le_comm₀ hB (div_pos (by nlinarith) hy), inv_div]
  exact (div_le_iff₀ (by nlinarith)).mpr hyx

private lemma two_pow_sub_pos {n : ℕ} (i : Fin n) : (0 : ℝ) < 2 ^ (n - i.1) - 1 := by
  have h2 : (2 : ℝ) ^ 1 ≤ 2 ^ (n - i.1) := pow_le_pow_right₀ (by norm_num) (by omega); linarith

private lemma seminorm_pos_of_ne_zero {f : Seminorm 𝕜 V} (hf : ∀ v, f v = 0 → v = 0) {u : V}
    (hu : u ≠ 0) : 0 < f u :=
  (apply_nonneg f u).lt_of_ne' fun h0 ↦ hu (hf u h0)

/-- For a definite seminorm `f` and $f$-minimal bases `b` and `e`, `f (b i) / f (e i)` lies in
`[(√(i + 1))⁻¹, √(i + 1)]`. -/
theorem IsMinimalBasis.div_bounds_of_isMinimalBasis {n : ℕ} {b e : OrthonormalBasis (Fin n) 𝕜 V}
    {f : Seminorm 𝕜 V} (hf : ∀ v, f v = 0 → v = 0) (hb : IsMinimalBasis b f)
    (he : IsMinimalBasis e f) (i : Fin n) :
    (Real.sqrt (i.1 + 1))⁻¹ ≤ f (b i) / f (e i) ∧ f (b i) / f (e i) ≤ Real.sqrt (i.1 + 1) :=
  div_bounds_of_cross_le (seminorm_pos_of_ne_zero hf (e.orthonormal.ne_zero i))
    (Real.sqrt_pos.mpr (by positivity)) (hb.apply_le_sqrt_mul_of_monotone he.monotone i)
    (he.apply_le_sqrt_mul_of_monotone hb.monotone i)

/-- For a definite seminorm `f`, $f$-minimal `b`, and increasing $f$-maximal `e`,
`f (b i) / f (e i)` lies in `[(√(i + 1) * (2 ^ (n - i) - 1))⁻¹, √(i + 1)]`. -/
theorem IsMinimalBasis.div_bounds_of_isIncreasingMaximalBasis {n : ℕ}
    {b e : OrthonormalBasis (Fin n) 𝕜 V} {f : Seminorm 𝕜 V} (hf : ∀ v, f v = 0 → v = 0)
    (hb : IsMinimalBasis b f) (he : IsIncreasingMaximalBasis e f) (i : Fin n) :
    (Real.sqrt (i.1 + 1) * (2 ^ (n - i.1) - 1))⁻¹ ≤ f (b i) / f (e i) ∧
      f (b i) / f (e i) ≤ Real.sqrt (i.1 + 1) := by
  have he_mono := ((isIncreasingMaximalBasis_iff e f).mp he).1
  have hyx := he.isHierInvTriangle.apply_le_mul_sqrt_mul_of_monotone hb.monotone he_mono i
  rw [mul_comm (2 ^ (n - i.1) - 1) (Real.sqrt (i.1 + 1))] at hyx
  exact div_bounds_of_cross_le (seminorm_pos_of_ne_zero hf (e.orthonormal.ne_zero i))
    (mul_pos (Real.sqrt_pos.mpr (by positivity)) (two_pow_sub_pos i))
    (hb.apply_le_sqrt_mul_of_monotone he_mono i) hyx

/-- Reversed-index comparison between an $f$-minimal basis `b` and an $f$-maximal basis `d`. -/
theorem IsMinimalBasis.div_bounds_rev_of_isMaximalBasis {n : ℕ}
    {b d : OrthonormalBasis (Fin n) 𝕜 V} {f : Seminorm 𝕜 V} (hf : ∀ v, f v = 0 → v = 0)
    (hb : IsMinimalBasis b f) (hd : IsMaximalBasis d f) (i : Fin n) :
    (Real.sqrt (i.1 + 1) * (2 ^ (n - i.1) - 1))⁻¹ ≤ f (b i) / f (d i.rev) ∧
      f (b i) / f (d i.rev) ≤ Real.sqrt (i.1 + 1) := by
  simpa only [OrthonormalBasis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply] using
    hb.div_bounds_of_isIncreasingMaximalBasis hf hd.isIncreasingMaximalBasis_reindex_revPerm i

/-- For a definite seminorm `f` and increasing $f$-maximal bases `b` and `e`, `f (b i) / f (e i)`
lies in `[(√(i + 1) * (2 ^ (n - i) - 1))⁻¹, √(i + 1) * (2 ^ (n - i) - 1)]`. -/
theorem IsIncreasingMaximalBasis.div_bounds_of_isIncreasingMaximalBasis {n : ℕ}
    {b e : OrthonormalBasis (Fin n) 𝕜 V} {f : Seminorm 𝕜 V} (hf : ∀ v, f v = 0 → v = 0)
    (hb : IsIncreasingMaximalBasis b f) (he : IsIncreasingMaximalBasis e f) (i : Fin n) :
    (Real.sqrt (i.1 + 1) * (2 ^ (n - i.1) - 1))⁻¹ ≤ f (b i) / f (e i) ∧
      f (b i) / f (e i) ≤ Real.sqrt (i.1 + 1) * (2 ^ (n - i.1) - 1) := by
  have hb_mono := ((isIncreasingMaximalBasis_iff b f).mp hb).1
  have he_mono := ((isIncreasingMaximalBasis_iff e f).mp he).1
  have hxy := hb.isHierInvTriangle.apply_le_mul_sqrt_mul_of_monotone he_mono hb_mono i
  have hyx := he.isHierInvTriangle.apply_le_mul_sqrt_mul_of_monotone hb_mono he_mono i
  rw [mul_comm (2 ^ (n - i.1) - 1) (Real.sqrt (i.1 + 1))] at hxy hyx
  exact div_bounds_of_cross_le (seminorm_pos_of_ne_zero hf (e.orthonormal.ne_zero i))
    (mul_pos (Real.sqrt_pos.mpr (by positivity)) (two_pow_sub_pos i)) hxy hyx

/-- Reversed-index comparison between two $f$-maximal orthonormal bases `d₁` and `d₂`. -/
theorem IsMaximalBasis.div_bounds_rev_of_isMaximalBasis {n : ℕ}
    {d₁ d₂ : OrthonormalBasis (Fin n) 𝕜 V} {f : Seminorm 𝕜 V} (hf : ∀ v, f v = 0 → v = 0)
    (hd₁ : IsMaximalBasis d₁ f) (hd₂ : IsMaximalBasis d₂ f) (i : Fin n) :
    (Real.sqrt (i.1 + 1) * (2 ^ (n - i.1) - 1))⁻¹ ≤ f (d₁ i.rev) / f (d₂ i.rev) ∧
      f (d₁ i.rev) / f (d₂ i.rev) ≤ Real.sqrt (i.1 + 1) * (2 ^ (n - i.1) - 1) := by
  simpa only [OrthonormalBasis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply] using
    hd₁.isIncreasingMaximalBasis_reindex_revPerm.div_bounds_of_isIncreasingMaximalBasis hf
      hd₂.isIncreasingMaximalBasis_reindex_revPerm i

/-- For every `i : Fin n`, `√(i + 1) * (2 ^ (n - i) - 1) ≤ 2 ^ n - 1`. -/
theorem sqrt_mul_two_pow_sub_one_le {n : ℕ} (i : Fin n) :
    Real.sqrt (i.1 + 1) * (2 ^ (n - i.1) - 1) ≤ 2 ^ n - 1 := by
  have hpow_sq : ∀ k : ℕ, (k : ℝ) + 1 ≤ ((2 : ℝ) ^ k) ^ 2 := fun k ↦ by
    induction k with
    | zero => norm_num
    | succ k ih => push_cast [pow_succ]; linarith
  have hsqrt_le : Real.sqrt (i.1 + 1) ≤ (2 : ℝ) ^ i.1 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hpow_sq i.1⟩
  have hpow_ge_one : (1 : ℝ) ≤ (2 : ℝ) ^ i.1 := one_le_pow₀ (by norm_num)
  calc
    Real.sqrt (i.1 + 1) * (2 ^ (n - i.1) - 1)
      ≤ (2 : ℝ) ^ i.1 * (2 ^ (n - i.1) - 1) :=
        mul_le_mul_of_nonneg_right hsqrt_le (two_pow_sub_pos i).le
    _ = (2 : ℝ) ^ (i.1 + (n - i.1)) - (2 : ℝ) ^ i.1 := by rw [mul_sub_one, ← pow_add]
    _ = (2 : ℝ) ^ n - (2 : ℝ) ^ i.1 := by rw [Nat.add_sub_of_le i.2.le]
    _ ≤ 2 ^ n - 1 := by linarith

private lemma widen_div_bounds {n : ℕ} (i : Fin n) {r : ℝ}
    (h : (Real.sqrt (i.1 + 1) * (2 ^ (n - i.1) - 1))⁻¹ ≤ r ∧
      r ≤ Real.sqrt (i.1 + 1) * (2 ^ (n - i.1) - 1)) :
    (2 ^ n - 1 : ℝ)⁻¹ ≤ r ∧ r ≤ 2 ^ n - 1 := by
  have hpos : (0 : ℝ) < Real.sqrt (i.1 + 1) * (2 ^ (n - i.1) - 1) :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (two_pow_sub_pos i)
  exact ⟨(inv_anti₀ hpos (sqrt_mul_two_pow_sub_one_le i)).trans h.1,
    h.2.trans (sqrt_mul_two_pow_sub_one_le i)⟩

private lemma sqrt_le_mul_two_pow_sub_one {n : ℕ} (i : Fin n) :
    Real.sqrt (i.1 + 1) ≤ Real.sqrt (i.1 + 1) * (2 ^ (n - i.1) - 1) := by
  have hpow : (2 : ℝ) ^ 1 ≤ 2 ^ (n - i.1) := pow_le_pow_right₀ (by norm_num) (by omega)
  exact le_mul_of_one_le_right (Real.sqrt_nonneg _) (by linarith)

/-- Uniform $(2^n - 1)$ comparability for any two $f$-minimal bases on a definite seminorm `f`. -/
theorem IsMinimalBasis.uniform_div_bounds_of_isMinimalBasis {n : ℕ}
    {b e : OrthonormalBasis (Fin n) 𝕜 V} {f : Seminorm 𝕜 V} (hf : ∀ v, f v = 0 → v = 0)
    (hb : IsMinimalBasis b f) (he : IsMinimalBasis e f) (i : Fin n) :
    (2 ^ n - 1 : ℝ)⁻¹ ≤ f (b i) / f (e i) ∧ f (b i) / f (e i) ≤ 2 ^ n - 1 := by
  obtain ⟨hl, hu⟩ := hb.div_bounds_of_isMinimalBasis hf he i
  have hle := sqrt_le_mul_two_pow_sub_one i
  exact widen_div_bounds i ⟨(inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hle).trans hl,
    hu.trans hle⟩

/-- Uniform $(2^n - 1)$ comparability between $f$-minimal and increasing $f$-maximal bases. -/
theorem IsMinimalBasis.uniform_div_bounds_of_isIncreasingMaximalBasis {n : ℕ}
    {b e : OrthonormalBasis (Fin n) 𝕜 V} {f : Seminorm 𝕜 V} (hf : ∀ v, f v = 0 → v = 0)
    (hb : IsMinimalBasis b f) (he : IsIncreasingMaximalBasis e f) (i : Fin n) :
    (2 ^ n - 1 : ℝ)⁻¹ ≤ f (b i) / f (e i) ∧ f (b i) / f (e i) ≤ 2 ^ n - 1 := by
  obtain ⟨hl, hu⟩ := hb.div_bounds_of_isIncreasingMaximalBasis hf he i
  exact widen_div_bounds i ⟨hl, hu.trans (sqrt_le_mul_two_pow_sub_one i)⟩

/-- Uniform $(2^n - 1)$ comparability for any two increasing $f$-maximal bases. -/
theorem IsIncreasingMaximalBasis.uniform_div_bounds_of_isIncreasingMaximalBasis {n : ℕ}
    {b e : OrthonormalBasis (Fin n) 𝕜 V} {f : Seminorm 𝕜 V} (hf : ∀ v, f v = 0 → v = 0)
    (hb : IsIncreasingMaximalBasis b f) (he : IsIncreasingMaximalBasis e f) (i : Fin n) :
    (2 ^ n - 1 : ℝ)⁻¹ ≤ f (b i) / f (e i) ∧ f (b i) / f (e i) ≤ 2 ^ n - 1 :=
  widen_div_bounds i (hb.div_bounds_of_isIncreasingMaximalBasis hf he i)

/-- Uniform $(2^n - 1)$ comparability for any two $f$-maximal bases on a definite seminorm `f`. -/
theorem IsMaximalBasis.uniform_div_bounds_of_isMaximalBasis {n : ℕ}
    {d₁ d₂ : OrthonormalBasis (Fin n) 𝕜 V} {f : Seminorm 𝕜 V} (hf : ∀ v, f v = 0 → v = 0)
    (hd₁ : IsMaximalBasis d₁ f) (hd₂ : IsMaximalBasis d₂ f) (i : Fin n) :
    (2 ^ n - 1 : ℝ)⁻¹ ≤ f (d₁ i) / f (d₂ i) ∧ f (d₁ i) / f (d₂ i) ≤ 2 ^ n - 1 := by
  simpa only [Fin.rev_rev] using widen_div_bounds i.rev
    (hd₁.div_bounds_rev_of_isMaximalBasis hf hd₂ i.rev)

/-! ### 5. Transfer of the inverted triangle property under difference orthogonality -/

/-- **Transfer of the inverted triangle property**: if `b` and `e` are `Fin n`-indexed orthonormal
bases whose `f`-seminorms are comparable within factor `c ≥ 1`, `b` satisfies $P_f(c_1)$, and for
every `i ≠ j` there exists `α_ij : 𝕜` with `‖α_ij‖ < α` (`α ≥ 1`) and
`⟪e i - b i, e j - α_ij • b j⟫_𝕜 = 0`, then `e` satisfies $P_f(\alpha c^2 c_1^2)$. -/
theorem IsInvTriangle.transfer_of_inner_orthogonality {n : ℕ}
    {b e : OrthonormalBasis (Fin n) 𝕜 V} {f : Seminorm 𝕜 V} {c c₁ α : ℝ}
    (hb : IsInvTriangle b f c₁) (hc : 1 ≤ c)
    (hcomp : ∀ i : Fin n, f (e i) / c ≤ f (b i) ∧ f (b i) ≤ c * f (e i)) (hα : 1 ≤ α)
    (horth : ∀ i j : Fin n, i ≠ j → ∃ α_ij : 𝕜, ‖α_ij‖ < α ∧
      ⟪e i - b i, e j - α_ij • b j⟫_𝕜 = 0) :
    IsInvTriangle e f (α * c ^ 2 * c₁ ^ 2) := by
  have hc_pos : 0 < c := by linarith
  obtain ⟨hc₁_nonneg, hb_inner⟩ := (isInvTriangle_iff_forall_inner_left b f c₁).mp hb
  have hα_nonneg : 0 ≤ α := by linarith
  have hfe_le : ∀ j : Fin n, f (e j) ≤ c * f (b j) := fun j ↦ by
    have hdiv := (div_le_iff₀ hc_pos).mp (hcomp j).1; linarith
  have hinner_bound : ∀ i j : Fin n, ‖⟪b i, e j⟫_𝕜‖ ≤ α * ‖⟪e i, b j⟫_𝕜‖ := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; rw [norm_inner_symm (b i) (e i)]
      exact le_mul_of_one_le_left (norm_nonneg _) hα
    · obtain ⟨α_ij, hα_lt, hzero⟩ := horth i j hij
      have hexp : ⟪b i, e j⟫_𝕜 = -(α_ij * ⟪e i, b j⟫_𝕜) := by
        simp only [inner_sub_left, inner_sub_right, inner_smul_right, e.inner_eq_zero hij,
          b.inner_eq_zero hij, zero_sub, sub_zero] at hzero
        linear_combination -hzero
      rw [hexp, norm_neg, norm_mul]
      exact mul_le_mul_of_nonneg_right hα_lt.le (norm_nonneg _)
  have hrow_bound : ∀ i : Fin n,
      ∑ j : Fin n, ‖⟪b i, e j⟫_𝕜‖ * f (e j) ≤ α * c ^ 2 * c₁ * f (b i) := fun i ↦ by
    calc
      ∑ j : Fin n, ‖⟪b i, e j⟫_𝕜‖ * f (e j)
        ≤ ∑ j : Fin n, (α * ‖⟪e i, b j⟫_𝕜‖) * (c * f (b j)) := Finset.sum_le_sum fun j _ ↦
          mul_le_mul (hinner_bound i j) (hfe_le j) (apply_nonneg f (e j)) (by positivity)
      _ = α * c * ∑ j : Fin n, ‖⟪b j, e i⟫_𝕜‖ * f (b j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_inner_symm (e i) (b j)]; ring
      _ ≤ α * c * (c₁ * f (e i)) := mul_le_mul_of_nonneg_left (hb_inner (e i)) (by positivity)
      _ ≤ α * c * (c₁ * (c * f (b i))) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hfe_le i) hc₁_nonneg) (by positivity)
      _ = α * c ^ 2 * c₁ * f (b i) := by ring
  rw [isInvTriangle_iff_forall_inner_left]
  refine ⟨by positivity, fun v ↦ ?_⟩
  calc
    ∑ j : Fin n, ‖⟪e j, v⟫_𝕜‖ * f (e j)
      = ∑ j : Fin n, ‖∑ i : Fin n, ⟪e j, b i⟫_𝕜 * ⟪b i, v⟫_𝕜‖ * f (e j) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [b.sum_inner_mul_inner (e j) v]
    _ ≤ ∑ j : Fin n, (∑ i : Fin n, ‖⟪e j, b i⟫_𝕜 * ⟪b i, v⟫_𝕜‖) * f (e j) :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (norm_sum_le _ _) (apply_nonneg f (e j))
    _ = ∑ i : Fin n, ‖⟪b i, v⟫_𝕜‖ * (∑ j : Fin n, ‖⟪b i, e j⟫_𝕜‖ * f (e j)) := by
        simp_rw [Finset.sum_mul, norm_mul, norm_inner_symm (e _) (b _)]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ ∑ i : Fin n, ‖⟪b i, v⟫_𝕜‖ * (α * c ^ 2 * c₁ * f (b i)) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hrow_bound i) (norm_nonneg _)
    _ = α * c ^ 2 * c₁ * ∑ i : Fin n, ‖⟪b i, v⟫_𝕜‖ * f (b i) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ α * c ^ 2 * c₁ * (c₁ * f v) := mul_le_mul_of_nonneg_left (hb_inner v) (by positivity)
    _ = α * c ^ 2 * c₁ ^ 2 * f v := by ring

end GeneralTheory

end Papers.arxiv_2303_03210
