module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuliy Baryshnikov, Joseph Root, "A
   Topological Proof of The Gibbard-Satterthwaite Theorem", arXiv:2309.03123 (v1),
   https://arxiv.org/abs/2309.03123v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_03123.CoversAndNerves

import Mathlib.Analysis.Convex.Contractible
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# Linear Subspace Arrangement Model of the Profile Nerve

This module formalizes the geometric subspace-arrangement construction in Section 4.2 (*The
topology of `N_𝒫` and `N_A`*, `main.tex:180-221`) of Yuliy Baryshnikov and Joseph Root, *A
Topological Proof of the Gibbard-Satterthwaite Theorem* (`arXiv:2309.03123v1`), under standard Lean
axioms:

1. **Zero-sum utility cones, arrangement manifold `M`, and nerve `N_M`** (`main.tex:182-190`):
   - `zeroSumSubspace n` (`W = {x ∈ ℝ^n : ∑ i, x_i = 0}`), of dimension `n - 1`, and
     `ArrangementSpace n N` (`V = W^N`), of dimension `N (n - 1)`.
   - Single-voter open halfspaces `singleVoterCone` (`K_{ij}^±`), product cones `profileCone`
     (`K_{ij}^σ`), open union `arrangementSet n N` (`M = ⋃ K_{ij}^σ`), nerve `manifoldNerve n N`
     (`N_M`), and good-cover homotopy equivalence `manifoldNerveHomotopyEquiv` (`|N_M| ≃ₕ M`).
2. **Simplicial isomorphism `N_M = N_𝒫`** (`main.tex:192-201`):
   - `manifoldNerve_eq_profileNerve`: proved via uniform zero-sum `ε`-perturbation breaking ties
     for `N_M ≤ N_𝒫` and zero-sum centered utility representations for `N_𝒫 ≤ N_M`.
3. **Subspace arrangement complement `M = V \ ⋃_{λ ∈ Λ} R^λ`** (`main.tex:208-219`, `Claim`):
   - `EdgeColoring n N` (`Λ`), `arrangementSubspace lam` (`R^λ`), and
     `arrangementSet_eq_compl_iUnion`.

## Main declarations

- `Papers.arxiv_2309_03123.zeroSumSubspace`, `Papers.arxiv_2309_03123.ArrangementSpace`,
  `Papers.arxiv_2309_03123.singleVoterCone`, `Papers.arxiv_2309_03123.profileCone`,
  `Papers.arxiv_2309_03123.arrangementSet`, `Papers.arxiv_2309_03123.manifoldNerve`,
  `Papers.arxiv_2309_03123.manifoldNerveHomotopyEquiv`
- `Papers.arxiv_2309_03123.manifoldNerve_eq_profileNerve`
- `Papers.arxiv_2309_03123.EdgeColoring`, `Papers.arxiv_2309_03123.arrangementSubspace`,
  `Papers.arxiv_2309_03123.arrangementSet_eq_compl_iUnion`

## Source correspondence

- `main.tex:182-190`: `zeroSumSubspace`, `ArrangementSpace`, `singleVoterCone`, `profileCone`,
  `arrangementSet`, `manifoldNerve`, `manifoldNerveHomotopyEquiv`.
- `main.tex:192-201`: `manifoldNerve_eq_profileNerve`.
- `main.tex:208-219` (`Claim`): `EdgeColoring`, `arrangementSubspace`,
  `arrangementSet_eq_compl_iUnion`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_03123

open AbstractSimplicialComplex SocialChoice

/-! ### 1. Zero-Sum Spaces, Open Cones, Manifold `M`, and Nerve `N_M` (`main.tex:182-190`) -/

private def coordSumLinearMap (n : ℕ) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ where
  toFun x := ∑ i : Fin n, x i
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.mul_sum]

/-- Zero-sum subspace `W = {x ∈ ℝ^n : ∑ i, x_i = 0}` (`main.tex:182`). -/
def zeroSumSubspace (n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  LinearMap.ker (coordSumLinearMap n)

theorem zeroSumSubspace_def (n : ℕ) :
    (zeroSumSubspace n : Set (EuclideanSpace ℝ (Fin n))) =
      { x : EuclideanSpace ℝ (Fin n) | ∑ i : Fin n, x i = 0 } := by
  rfl

@[simp]
theorem mem_zeroSumSubspace_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ zeroSumSubspace n ↔ ∑ i : Fin n, x i = 0 := by
  rfl

/-- `W = zeroSumSubspace n` has dimension `n - 1` (`main.tex:182`). -/
@[simp]
theorem finrank_zeroSumSubspace (n : ℕ) :
    Module.finrank ℝ (zeroSumSubspace n) = n - 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton (zeroSumSubspace 0) :=
      ⟨fun x y ↦ Subtype.ext (Subsingleton.elim x.1 y.1)⟩
    exact Module.finrank_zero_of_subsingleton
  · have hrng : LinearMap.range (coordSumLinearMap n) = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro r
      let i0 : Fin n := ⟨0, hn⟩
      refine ⟨EuclideanSpace.single i0 r, ?_⟩
      change ∑ i : Fin n, EuclideanSpace.single i0 r i = r
      simp
    have hker := LinearMap.finrank_range_add_finrank_ker (coordSumLinearMap n)
    rw [hrng, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at hker
    change Module.finrank ℝ (LinearMap.ker (coordSumLinearMap n)) = n - 1
    omega

/-- Centering helper projecting any vector `v : Fin n → ℝ` into `zeroSumSubspace n` by subtracting
its coordinate mean, preserving all pairwise coordinate differences. -/
private def centerToZeroSum {n : ℕ} (v : Fin n → ℝ) : zeroSumSubspace n :=
  ⟨WithLp.toLp 2 (fun i : Fin n ↦ v i - (∑ k : Fin n, v k) / (n : ℝ)), by
    rw [mem_zeroSumSubspace_iff]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      simp [Finset.sum_sub_distrib, mul_div_cancel₀ _ hn0]⟩

private lemma centerToZeroSum_sub {n : ℕ} (v : Fin n → ℝ) (i j : Fin n) :
    (centerToZeroSum v : EuclideanSpace ℝ (Fin n)) i -
        (centerToZeroSum v : EuclideanSpace ℝ (Fin n)) j =
      v i - v j := by
  change (v i - (∑ k : Fin n, v k) / (n : ℝ)) - (v j - (∑ k : Fin n, v k) / (n : ℝ)) = v i - v j
  ring

/-- Ambient `N(n - 1)`-dimensional profile utility space `V = W^N` (`main.tex:182`). -/
abbrev ArrangementSpace (n N : ℕ) : Type :=
  Fin N → zeroSumSubspace n

/-- `V = ArrangementSpace n N` has real dimension `N * (n - 1)` (`main.tex:182`). -/
@[simp]
theorem finrank_arrangementSpace (n N : ℕ) :
    Module.finrank ℝ (ArrangementSpace n N) = N * (n - 1) := by
  simp [ArrangementSpace, Module.finrank_pi_fintype]

/-- Single-voter open halfspace `K_{ij}^+ = {x ∈ W : x_i > x_j}` (`v.2 = true`) and
`K_{ij}^- = {x ∈ W : x_i < x_j}` (`v.2 = false`) (`main.tex:184`). -/
def singleVoterCone {n : ℕ} (v : PrefVertex n) : Set (zeroSumSubspace n) :=
  if v.2 then
    { x : zeroSumSubspace n |
      (x : EuclideanSpace ℝ (Fin n)) v.1.1.2 < (x : EuclideanSpace ℝ (Fin n)) v.1.1.1 }
  else
    { x : zeroSumSubspace n |
      (x : EuclideanSpace ℝ (Fin n)) v.1.1.1 < (x : EuclideanSpace ℝ (Fin n)) v.1.1.2 }

theorem singleVoterCone_def {n : ℕ} (v : PrefVertex n) :
    singleVoterCone v =
      if v.2 then
        { x : zeroSumSubspace n |
          (x : EuclideanSpace ℝ (Fin n)) v.1.1.2 < (x : EuclideanSpace ℝ (Fin n)) v.1.1.1 }
      else
        { x : zeroSumSubspace n |
          (x : EuclideanSpace ℝ (Fin n)) v.1.1.1 < (x : EuclideanSpace ℝ (Fin n)) v.1.1.2 } := by
  rfl

@[simp]
theorem mem_singleVoterCone_iff {n : ℕ} {v : PrefVertex n} {x : zeroSumSubspace n} :
    x ∈ singleVoterCone v ↔
      if v.2 then
        (x : EuclideanSpace ℝ (Fin n)) v.1.1.2 < (x : EuclideanSpace ℝ (Fin n)) v.1.1.1
      else
        (x : EuclideanSpace ℝ (Fin n)) v.1.1.1 < (x : EuclideanSpace ℝ (Fin n)) v.1.1.2 := by
  rw [singleVoterCone_def]
  cases v.2 <;> simp

/-- Each single-voter halfspace `K_{ij}^±` is open in `W`. -/
theorem singleVoterCone_isOpen {n : ℕ} (v : PrefVertex n) : IsOpen (singleVoterCone v) := by
  have hcont (k : Fin n) : Continuous fun x : zeroSumSubspace n ↦
      (x : EuclideanSpace ℝ (Fin n)) k :=
    (EuclideanSpace.proj k).continuous.comp continuous_subtype_val
  rw [singleVoterCone_def]
  cases v.2
  · exact isOpen_lt (hcont v.1.1.1) (hcont v.1.1.2)
  · exact isOpen_lt (hcont v.1.1.2) (hcont v.1.1.1)

/-- Each single-voter halfspace `K_{ij}^±` is convex. -/
theorem singleVoterCone_convex {n : ℕ} (v : PrefVertex n) : Convex ℝ (singleVoterCone v) := by
  intro x hx y hy a b ha hb hab
  rw [mem_singleVoterCone_iff] at hx hy ⊢
  cases h : v.2
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hx hy ⊢
    change a * (x : EuclideanSpace ℝ (Fin n)) v.1.1.1 +
        b * (y : EuclideanSpace ℝ (Fin n)) v.1.1.1 <
      a * (x : EuclideanSpace ℝ (Fin n)) v.1.1.2 +
        b * (y : EuclideanSpace ℝ (Fin n)) v.1.1.2
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · nlinarith
  · simp only [h, ↓reduceIte] at hx hy ⊢
    change a * (x : EuclideanSpace ℝ (Fin n)) v.1.1.2 +
        b * (y : EuclideanSpace ℝ (Fin n)) v.1.1.2 <
      a * (x : EuclideanSpace ℝ (Fin n)) v.1.1.1 +
        b * (y : EuclideanSpace ℝ (Fin n)) v.1.1.1
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · nlinarith

/-- Each single-voter halfspace `K_{ij}^±` is nonempty. -/
theorem singleVoterCone_nonempty {n : ℕ} (v : PrefVertex n) :
    (singleVoterCone v).Nonempty := by
  rcases v with ⟨⟨⟨i, j⟩, hij⟩, b⟩
  have hne : i ≠ j := ne_of_lt hij
  cases b
  · refine ⟨⟨EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single i (1 : ℝ), ?_⟩, ?_⟩
    · simp [Finset.sum_sub_distrib]
    · simp [hne, hne.symm]
  · refine ⟨⟨EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ), ?_⟩, ?_⟩
    · simp [Finset.sum_sub_distrib]
    · simp [hne, hne.symm]

/-- Open polyhedral cone `K_{ij}^σ = {x ∈ V : ∀ l, x_l ∈ K_{ij}^{σ_l}}` (`main.tex:185`). -/
def profileCone {n N : ℕ} (v : ProfileVertex n N) : Set (ArrangementSpace n N) :=
  { x | ∀ l : Fin N, x l ∈ singleVoterCone (v.1, v.2 l) }

theorem profileCone_def {n N : ℕ} (v : ProfileVertex n N) :
    profileCone v = { x | ∀ l : Fin N, x l ∈ singleVoterCone (v.1, v.2 l) } := by
  rfl

@[simp]
theorem mem_profileCone_iff {n N : ℕ} {v : ProfileVertex n N} {x : ArrangementSpace n N} :
    x ∈ profileCone v ↔ ∀ l : Fin N, x l ∈ singleVoterCone (v.1, v.2 l) := by
  rfl

/-- Each polyhedral cone `K_{ij}^σ` is open in `V`. -/
theorem profileCone_isOpen {n N : ℕ} (v : ProfileVertex n N) : IsOpen (profileCone v) := by
  have heq : profileCone v = ⋂ l : Fin N, (fun x : ArrangementSpace n N ↦ x l) ⁻¹'
      singleVoterCone (v.1, v.2 l) := by
    ext x; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun l ↦ (singleVoterCone_isOpen _).preimage (continuous_apply l)

/-- Each polyhedral cone `K_{ij}^σ` is convex (`main.tex:189`). -/
theorem profileCone_convex {n N : ℕ} (v : ProfileVertex n N) : Convex ℝ (profileCone v) :=
  fun _ hx _ hy _ _ ha hb hab l ↦ singleVoterCone_convex _ (hx l) (hy l) ha hb hab

/-- Each polyhedral cone `K_{ij}^σ` is nonempty. -/
theorem profileCone_nonempty {n N : ℕ} (v : ProfileVertex n N) : (profileCone v).Nonempty :=
  ⟨fun l ↦ (singleVoterCone_nonempty (v.1, v.2 l)).some,
    fun l ↦ (singleVoterCone_nonempty (v.1, v.2 l)).some_mem⟩

/-- Open manifold `M = ⋃_{(i, j, σ) ∈ I_𝒫} K_{ij}^σ ⊆ V` (`main.tex:187`). -/
def arrangementSet (n N : ℕ) : Set (ArrangementSpace n N) :=
  ⋃ v : ProfileVertex n N, profileCone v

theorem arrangementSet_def (n N : ℕ) :
    arrangementSet n N = ⋃ v : ProfileVertex n N, profileCone v := by
  rfl

@[simp]
theorem mem_arrangementSet_iff {n N : ℕ} {x : ArrangementSpace n N} :
    x ∈ arrangementSet n N ↔ ∃ v : ProfileVertex n N, x ∈ profileCone v :=
  Set.mem_iUnion

/-- `M = arrangementSet n N` is open in `V` (`main.tex:182`). -/
theorem arrangementSet_isOpen (n N : ℕ) : IsOpen (arrangementSet n N) :=
  isOpen_iUnion profileCone_isOpen

/-- The nerve `N_M` of the cone covering `{K_{ij}^σ}` (`main.tex:189`). -/
def manifoldNerve (n N : ℕ) : AbstractSimplicialComplex (ProfileVertex n N) :=
  AbstractSimplicialComplex.nerve (profileCone (n := n) (N := N)) profileCone_nonempty

theorem manifoldNerve_def (n N : ℕ) :
    manifoldNerve n N =
      AbstractSimplicialComplex.nerve (profileCone (n := n) (N := N)) profileCone_nonempty := by
  rfl

@[simp]
theorem mem_manifoldNerve_iff {n N : ℕ} {J : Finset (ProfileVertex n N)} :
    J ∈ manifoldNerve n N ↔ J.Nonempty ∧ (⋂ v ∈ J, profileCone v).Nonempty := by
  rw [manifoldNerve_def, AbstractSimplicialComplex.mem_nerve_iff]

/-- Every nonempty finite intersection of cones `K_{ij}^σ` is convex and hence contractible
(`main.tex:189`). -/
theorem profileCone_iInter_contractible {n N : ℕ} (s : Finset (ProfileVertex n N))
    (hne : (⋂ v ∈ s, profileCone v).Nonempty) :
    ContractibleSpace ↥(⋂ v ∈ s, profileCone v) :=
  (convex_iInter₂ fun v _ ↦ profileCone_convex v).contractibleSpace hne

/-- Good-cover homotopy equivalence `|N_M| ≃ₕ M` (`main.tex:180, 189`). -/
def manifoldNerveHomotopyEquiv (n N : ℕ) :
    ContinuousMap.HomotopyEquiv (Realization (manifoldNerve n N)) ↥(arrangementSet n N) :=
  nerveUnionHomotopyEquiv profileCone profileCone_isOpen profileCone_nonempty
    fun s _ hne ↦ profileCone_iInter_contractible s hne

/-! ### 2. Simplicial Isomorphism `N_M = N_𝒫` (`main.tex:192-201`) -/

/-- Strict linear preference induced by a utility vector `w ∈ W` with pairwise distinct entries,
where `i ≻ j ↔ w_j < w_i` (`main.tex:197`). -/
private def preferenceOfInjectiveUtility {n : ℕ} (w : zeroSumSubspace n)
    (hw : Function.Injective fun i : Fin n ↦ (w : EuclideanSpace ℝ (Fin n)) i) :
    LinearPreference (Fin n) where
  Prefers i j := (w : EuclideanSpace ℝ (Fin n)) j < (w : EuclideanSpace ℝ (Fin n)) i
  irrefl _ := lt_irrefl _
  trans _ _ _ h1 h2 := lt_trans h2 h1
  total _ _ hij := lt_or_gt_of_ne (fun h ↦ hij (hw h.symm))

/-- Uniform zero-sum `ε`-perturbation lemma (`main.tex:197-198`): for any
`x : ArrangementSpace n N`, there exist `ε > 0` and `y : ArrangementSpace n N` with
`|y^l_i - x^l_i| < ε / 2`, pairwise distinct entries in each `y^l`, and
`x^l_i < x^l_j → y^l_i < y^l_j` for all `l, i, j`. -/
private lemma exists_zeroSum_perturbation {n N : ℕ} (x : ArrangementSpace n N) :
    ∃ (ε : ℝ) (y : ArrangementSpace n N),
      0 < ε ∧
      (∀ (l : Fin N) (i : Fin n),
        |(y l : EuclideanSpace ℝ (Fin n)) i - (x l : EuclideanSpace ℝ (Fin n)) i| < ε / 2) ∧
      (∀ l : Fin N, Function.Injective fun i : Fin n ↦ (y l : EuclideanSpace ℝ (Fin n)) i) ∧
      (∀ (l : Fin N) (i j : Fin n),
        (x l : EuclideanSpace ℝ (Fin n)) i < (x l : EuclideanSpace ℝ (Fin n)) j →
        (y l : EuclideanSpace ℝ (Fin n)) i < (y l : EuclideanSpace ℝ (Fin n)) j) := by
  classical
  let triples : Finset (Fin N × Fin n × Fin n) :=
    Finset.univ.filter fun t ↦
      (x t.1 : EuclideanSpace ℝ (Fin n)) t.2.1 < (x t.1 : EuclideanSpace ℝ (Fin n)) t.2.2
  let gaps : Finset ℝ :=
    triples.image fun t ↦
      (x t.1 : EuclideanSpace ℝ (Fin n)) t.2.2 - (x t.1 : EuclideanSpace ℝ (Fin n)) t.2.1
  let ε : ℝ := if h : gaps.Nonempty then gaps.min' h else 1
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    split_ifs with h
    · have hmem : gaps.min' h ∈ gaps := Finset.min'_mem gaps h
      obtain ⟨t, ht, hEq⟩ := Finset.mem_image.mp hmem
      have hlt := (Finset.mem_filter.mp ht).2
      linarith
    · exact zero_lt_one
  have hε_le : ∀ (l : Fin N) (i j : Fin n),
      (x l : EuclideanSpace ℝ (Fin n)) i < (x l : EuclideanSpace ℝ (Fin n)) j →
      ε ≤ (x l : EuclideanSpace ℝ (Fin n)) j - (x l : EuclideanSpace ℝ (Fin n)) i := by
    intro l i j hlt
    have hmem : (x l : EuclideanSpace ℝ (Fin n)) j - (x l : EuclideanSpace ℝ (Fin n)) i ∈ gaps :=
      Finset.mem_image.mpr ⟨(l, i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    have hne : gaps.Nonempty := ⟨_, hmem⟩
    simp only [ε, hne, ↓reduceDIte]
    exact Finset.min'_le gaps _ hmem
  let c : zeroSumSubspace n := centerToZeroSum (fun i : Fin n ↦ -((i : ℕ) : ℝ))
  let Mc : ℝ := 1 + ∑ k : Fin n, |(c : EuclideanSpace ℝ (Fin n)) k|
  have hMc_pos : 0 < Mc := by
    have hsum_nn : 0 ≤ ∑ k : Fin n, |(c : EuclideanSpace ℝ (Fin n)) k| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hc_lt : ∀ i : Fin n, |(c : EuclideanSpace ℝ (Fin n)) i| < Mc := fun i ↦ by
    have hle : |(c : EuclideanSpace ℝ (Fin n)) i| ≤
        ∑ k : Fin n, |(c : EuclideanSpace ℝ (Fin n)) k| :=
      Finset.single_le_sum (f := fun k : Fin n ↦ |(c : EuclideanSpace ℝ (Fin n)) k|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    linarith
  let η : ℝ := ε / (4 * Mc)
  have hη_pos : 0 < η := div_pos hε_pos (by positivity)
  let y : ArrangementSpace n N := fun l ↦ x l + η • c
  have hclose : ∀ (l : Fin N) (i : Fin n),
      |(y l : EuclideanSpace ℝ (Fin n)) i - (x l : EuclideanSpace ℝ (Fin n)) i| < ε / 2 := by
    intro l i
    have hdiff : (y l : EuclideanSpace ℝ (Fin n)) i - (x l : EuclideanSpace ℝ (Fin n)) i =
        η * (c : EuclideanSpace ℝ (Fin n)) i := by
      change ((x l : EuclideanSpace ℝ (Fin n)) i + η * (c : EuclideanSpace ℝ (Fin n)) i) -
        (x l : EuclideanSpace ℝ (Fin n)) i = _
      ring
    rw [hdiff, abs_mul, abs_of_pos hη_pos]
    have hmul : η * |(c : EuclideanSpace ℝ (Fin n)) i| ≤ η * Mc :=
      mul_le_mul_of_nonneg_left (hc_lt i).le hη_pos.le
    have hηMc : η * Mc = ε / 4 := by
      dsimp only [η]
      field_simp
    linarith
  have hmono : ∀ (l : Fin N) (i j : Fin n),
      (x l : EuclideanSpace ℝ (Fin n)) i < (x l : EuclideanSpace ℝ (Fin n)) j →
      (y l : EuclideanSpace ℝ (Fin n)) i < (y l : EuclideanSpace ℝ (Fin n)) j := by
    intro l i j hlt
    have hgap := hε_le l i j hlt
    have hi := (abs_lt.mp (hclose l i)).2
    have hj := (abs_lt.mp (hclose l j)).1
    linarith
  have hinj : ∀ l : Fin N,
      Function.Injective fun i : Fin n ↦ (y l : EuclideanSpace ℝ (Fin n)) i := by
    intro l i j hij
    dsimp only at hij
    rcases lt_trichotomy ((x l : EuclideanSpace ℝ (Fin n)) i)
        ((x l : EuclideanSpace ℝ (Fin n)) j) with hlt | heq | hgt
    · exact absurd hij (hmono l i j hlt).ne
    · have hsub : (y l : EuclideanSpace ℝ (Fin n)) i - (y l : EuclideanSpace ℝ (Fin n)) j =
          η * ((c : EuclideanSpace ℝ (Fin n)) i - (c : EuclideanSpace ℝ (Fin n)) j) := by
        change ((x l : EuclideanSpace ℝ (Fin n)) i + η * (c : EuclideanSpace ℝ (Fin n)) i) -
          ((x l : EuclideanSpace ℝ (Fin n)) j + η * (c : EuclideanSpace ℝ (Fin n)) j) = _
        linarith
      rw [hij, sub_self, eq_comm, mul_eq_zero] at hsub
      have hcij : (c : EuclideanSpace ℝ (Fin n)) i - (c : EuclideanSpace ℝ (Fin n)) j = 0 :=
        hsub.resolve_left hη_pos.ne'
      rw [centerToZeroSum_sub] at hcij
      have hnat : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := by linarith
      exact Fin.ext (Nat.cast_injective hnat)
    · exact absurd hij.symm (hmono l j i hgt).ne
  exact ⟨ε, y, hε_pos, hclose, hinj, hmono⟩

/-- Zero-sum utility representation of a strict linear preference `P` (`main.tex:200-201`),
obtained by centering the lower-contour cardinality `|{b : i ≻ b}|`. -/
private def utilityOfPreference {n : ℕ} (P : LinearPreference (Fin n)) : zeroSumSubspace n := by
  classical
  exact centerToZeroSum fun i : Fin n ↦ ((Finset.univ.filter fun b : Fin n ↦ P.rel i b).card : ℝ)

private lemma utilityOfPreference_lt_of_rel {n : ℕ} (P : LinearPreference (Fin n))
    {i j : Fin n} (hij : P.rel i j) :
    (utilityOfPreference P : EuclideanSpace ℝ (Fin n)) j <
      (utilityOfPreference P : EuclideanSpace ℝ (Fin n)) i := by
  classical
  have hsub : (Finset.univ.filter fun b : Fin n ↦ P.rel j b) ⊂
      Finset.univ.filter fun b : Fin n ↦ P.rel i b := by
    rw [Finset.ssubset_iff_of_subset (fun b hb ↦ by
      rw [Finset.mem_filter] at hb ⊢
      exact ⟨hb.1, P.trans hij hb.2⟩)]
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩,
      fun hj ↦ P.irrefl j (Finset.mem_filter.mp hj).2⟩
  have hcard : ((Finset.univ.filter fun b : Fin n ↦ P.rel j b).card : ℝ) <
      ((Finset.univ.filter fun b : Fin n ↦ P.rel i b).card : ℝ) := by
    exact_mod_cast Finset.card_lt_card hsub
  have hdiff := centerToZeroSum_sub
    (fun a : Fin n ↦ ((Finset.univ.filter fun b : Fin n ↦ P.rel a b).card : ℝ)) i j
  unfold utilityOfPreference
  linarith

/-- **Lemma** (`main.tex:192-201`): The nerve `N_M` of
the zero-sum utility cone cover `{K_{ij}^σ}` is identical to the profile nerve `N_𝒫`. -/
theorem manifoldNerve_eq_profileNerve (n N : ℕ) :
    manifoldNerve n N = profileNerve n N := by
  ext J
  change J ∈ manifoldNerve n N ↔ J ∈ profileNerve n N
  rw [mem_manifoldNerve_iff, mem_profileNerve_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩
    obtain ⟨_, y, _, _, hinj, hmono⟩ := exists_zeroSum_perturbation x
    refine ⟨fun l ↦ preferenceOfInjectiveUtility (y l) (hinj l),
      Set.mem_iInter₂.mpr fun v hv ↦ ?_⟩
    rw [mem_profileCoverSet_iff]
    intro l
    have hxl := Set.mem_iInter₂.mp hx v hv l
    rw [mem_singleVoterCone_iff] at hxl
    rw [mem_prefCoverSet_iff]
    cases hb : v.2 l
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hxl ⊢
      exact hmono l v.1.1.1 v.1.1.2 hxl
    · simp only [hb, ↓reduceIte] at hxl ⊢
      exact hmono l v.1.1.2 v.1.1.1 hxl
  · rintro ⟨P, hP⟩
    refine ⟨fun l ↦ utilityOfPreference (P l), Set.mem_iInter₂.mpr fun v hv ↦ ?_⟩
    rw [mem_profileCone_iff]
    intro l
    have hPl := (mem_profileCoverSet_iff.mp (Set.mem_iInter₂.mp hP v hv)) l
    rw [mem_prefCoverSet_iff] at hPl
    rw [mem_singleVoterCone_iff]
    cases hb : v.2 l
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hPl ⊢
      exact utilityOfPreference_lt_of_rel (P l) hPl
    · simp only [hb, ↓reduceIte] at hPl ⊢
      exact utilityOfPreference_lt_of_rel (P l) hPl

/-! ### 3. Subspace Arrangement Complement `M = V \ ⋃_{λ ∈ Λ} R^λ` (`main.tex:208-219`) -/

/-- Edge colorings `Λ`: functions assigning a voter `λ(i, j) ∈ Fin N` to each ordered pair
`1 ≤ i < j ≤ n` (`main.tex:208`). -/
abbrev EdgeColoring (n N : ℕ) : Type :=
  OrderedPair n → Fin N

/-- Linear subspace `R^λ = {x ∈ V : ∀ (i < j), x^{λ(i, j)}_i = x^{λ(i, j)}_j}` (`main.tex:208`). -/
def arrangementSubspace {n N : ℕ} (lam : EdgeColoring n N) :
    Submodule ℝ (ArrangementSpace n N) where
  carrier := { x | ∀ p : OrderedPair n,
    (x (lam p) : EuclideanSpace ℝ (Fin n)) p.1.1 =
      (x (lam p) : EuclideanSpace ℝ (Fin n)) p.1.2 }
  zero_mem' p := by rfl
  add_mem' {x y} hx hy p := by
    change (x (lam p) : EuclideanSpace ℝ (Fin n)) p.1.1 +
        (y (lam p) : EuclideanSpace ℝ (Fin n)) p.1.1 =
      (x (lam p) : EuclideanSpace ℝ (Fin n)) p.1.2 +
        (y (lam p) : EuclideanSpace ℝ (Fin n)) p.1.2
    rw [hx p, hy p]
  smul_mem' r {x} hx p := by
    change r * (x (lam p) : EuclideanSpace ℝ (Fin n)) p.1.1 =
      r * (x (lam p) : EuclideanSpace ℝ (Fin n)) p.1.2
    rw [hx p]

theorem arrangementSubspace_def {n N : ℕ} (lam : EdgeColoring n N) :
    (arrangementSubspace lam : Set (ArrangementSpace n N)) =
      { x | ∀ p : OrderedPair n,
        (x (lam p) : EuclideanSpace ℝ (Fin n)) p.1.1 =
          (x (lam p) : EuclideanSpace ℝ (Fin n)) p.1.2 } := by
  rfl

@[simp]
theorem mem_arrangementSubspace_iff {n N : ℕ} {lam : EdgeColoring n N}
    {x : ArrangementSpace n N} :
    x ∈ arrangementSubspace lam ↔
      ∀ p : OrderedPair n,
        (x (lam p) : EuclideanSpace ℝ (Fin n)) p.1.1 =
          (x (lam p) : EuclideanSpace ℝ (Fin n)) p.1.2 := by
  rfl

/-- **Claim** (`main.tex:210-219`): The manifold `M` is the complement in `V` of the union of
linear subspaces `⋃_{λ ∈ Λ} R^λ`. -/
theorem arrangementSet_eq_compl_iUnion (n N : ℕ) :
    arrangementSet n N =
      (⋃ lam : EdgeColoring n N, (arrangementSubspace lam : Set (ArrangementSpace n N)))ᶜ := by
  classical
  ext x
  rw [mem_arrangementSet_iff, Set.mem_compl_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨⟨p, σ⟩, hx⟩ ⟨lam, hlam⟩
    have hxp := hx (lam p)
    have heq := (mem_arrangementSubspace_iff.mp hlam) p
    rw [mem_singleVoterCone_iff] at hxp
    cases hσ : σ (lam p)
    · simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hxp
      exact ne_of_lt hxp heq
    · simp only [hσ, ↓reduceIte] at hxp
      exact ne_of_gt hxp heq
  · intro hnot
    by_contra hx
    push Not at hx
    have hex : ∀ p : OrderedPair n, ∃ l : Fin N,
        (x l : EuclideanSpace ℝ (Fin n)) p.1.1 = (x l : EuclideanSpace ℝ (Fin n)) p.1.2 := by
      intro p
      by_contra hnone
      push Not at hnone
      let σ : Fin N → Bool := fun l ↦
        decide ((x l : EuclideanSpace ℝ (Fin n)) p.1.2 < (x l : EuclideanSpace ℝ (Fin n)) p.1.1)
      refine hx (p, σ) (mem_profileCone_iff.mpr fun l ↦ ?_)
      rw [mem_singleVoterCone_iff]
      by_cases hlt :
          (x l : EuclideanSpace ℝ (Fin n)) p.1.2 < (x l : EuclideanSpace ℝ (Fin n)) p.1.1
      · have hσ : σ l = true := decide_eq_true hlt
        simp [hσ, hlt]
      · have hσ : σ l = false := decide_eq_false hlt
        have hgt :
            (x l : EuclideanSpace ℝ (Fin n)) p.1.1 < (x l : EuclideanSpace ℝ (Fin n)) p.1.2 :=
          lt_of_le_of_ne (not_lt.mp hlt) (hnone l)
        simp [hσ, hgt]
    choose lam hlam using hex
    exact hnot ⟨lam, hlam⟩

end Papers.arxiv_2309_03123
