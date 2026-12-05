module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Universal minima of
   potentials of certain spherical designs contained in the fewest parallel hyperplanes",
   arXiv:2301.06623, https://arxiv.org/abs/2301.06623. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06623.DelsarteTheorems
public import Papers.arxiv_2301_06623.HigmanSims
public import Papers.arxiv_2301_06623.McLaughlin

/-!
# Three Symmetrized Sharp Configurations on `S^{20}` and `S^{21}`

Formalizes Section 5 (`main.tex` lines 531–587) of Sergiy
Borodachov's paper *"Universal minima of potentials of certain spherical designs contained in the
fewest parallel hyperplanes"* (`arXiv:2301.06623`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2301.06623».symmetrizeConfig`: antipodal symmetrization
  `\omega_N' := \omega_N \cup (-\omega_N)` as a `2N`-point configuration.
* `Papers.«arxiv-2301.06623».lemma_symm`: `Lemma \ref{symm}` (`main.tex` lines 538–543) showing
  that symmetrizing an antipode-free `m`-stiff configuration preserves `m`-stiffness and the
  `m`-dual set.
* `Papers.«arxiv-2301.06623».hs200`, `Papers.«arxiv-2301.06623».mcl324`,
  `Papers.«arxiv-2301.06623».mcl224`: the symmetrized Higman–Sims (`200` points on `S^{21}`) and
  McLaughlin (`324` and `224` points on `S^{20}`) `2`-stiff configurations, plus their
  `\widetilde{S}^{20} = S^{21} \cap H` realizations `mcl324OnH`, `mcl224OnH`.
* `Papers.«arxiv-2301.06623».proposition_thsym`,
  `Papers.«arxiv-2301.06623».proposition_thsym_tildeS20`: `Proposition \ref{thsym}` (`main.tex`
  lines 577–587) on universal minima for `hs200`, `mcl324`, and `mcl224`.

## Source correspondence & errata

`main.tex` §5 (`\label{sy}`, `\label{symm}`, Cases I & II,
`\label{thsym}`, lines 531–587). Errata: None.
-/

public section
noncomputable section
namespace Papers.arxiv_2301_06623

open Metric Polynomial Quadrature
open scoped RealInnerProductSpace

/-! ### 1. Symmetrization of Spherical Configurations and `Lemma \ref{symm}` -/

/-- Antipodal symmetrization `\omega_N' := \omega_N \cup (-\omega_N)` of an `N`-point
configuration on `UnitSphere d`, indexed by `Fin (2 * N)`. -/
def symmetrizeConfig {d N : ℕ} (ω : Fin N → UnitSphere d) : Fin (2 * N) → UnitSphere d :=
  fun i ↦ if hi : i.val < N then ω ⟨i.val, hi⟩ else -ω ⟨i.val - N, by omega⟩

/-- Definitional unfolding of `symmetrizeConfig`. -/
theorem symmetrizeConfig_def {d N : ℕ} (ω : Fin N → UnitSphere d) :
    symmetrizeConfig ω =
      fun i ↦ if hi : i.val < N then ω ⟨i.val, hi⟩ else -ω ⟨i.val - N, by omega⟩ := by rfl

/-- Evaluation lemma for `symmetrizeConfig`. -/
@[simp, grind =]
theorem symmetrizeConfig_apply {d N : ℕ} (ω : Fin N → UnitSphere d) (i : Fin (2 * N)) :
    symmetrizeConfig ω i =
      if hi : i.val < N then ω ⟨i.val, hi⟩ else -ω ⟨i.val - N, by omega⟩ := by rfl

/-- The range of `symmetrizeConfig ω` is `Set.range ω ∪ Neg.neg '' Set.range ω`. -/
theorem range_symmetrizeConfig {d N : ℕ} (ω : Fin N → UnitSphere d) :
    Set.range (symmetrizeConfig ω) = Set.range ω ∪ Neg.neg '' Set.range ω := by
  ext x; simp only [Set.mem_range, Set.mem_union, Set.mem_image]
  constructor
  · rintro ⟨i, rfl⟩
    rw [symmetrizeConfig_apply]; split_ifs with hi
    · exact Or.inl ⟨⟨i.val, hi⟩, rfl⟩
    · exact Or.inr ⟨ω ⟨i.val - N, by omega⟩, ⟨⟨i.val - N, by omega⟩, rfl⟩, rfl⟩
  · rintro (⟨j, rfl⟩ | ⟨_, ⟨j, rfl⟩, rfl⟩)
    · refine ⟨⟨j.val, by omega⟩, ?_⟩
      simp [symmetrizeConfig_apply, j.isLt]
    · refine ⟨⟨j.val + N, by omega⟩, ?_⟩
      simp [symmetrizeConfig_apply, show ¬(j.val + N < N) by omega]

/-- If `ω` is injective and contains no antipodal pair, then `symmetrizeConfig ω` is injective. -/
theorem symmetrizeConfig_injective {d N : ℕ} {ω : Fin N → UnitSphere d}
    (hinj : Function.Injective ω) (hno : ∀ i j : Fin N, ω i ≠ -ω j) :
    Function.Injective (symmetrizeConfig ω) := by
  intro i j hij
  simp only [symmetrizeConfig_apply] at hij
  split_ifs at hij with hi hj hj
  · have heq := congrArg Fin.val (hinj hij); exact Fin.ext heq
  · exact absurd hij (hno _ _)
  · exact absurd hij.symm (hno _ _)
  · have heq := congrArg Fin.val (hinj (neg_inj.mp hij))
    dsimp only at heq; exact Fin.ext (by omega)

/-- The dot-product set of `symmetrizeConfig ω` at `z` is `dotSet ω z ∪ (-dotSet ω z)`. -/
theorem dotSet_symmetrizeConfig {d N : ℕ} (ω : Fin N → UnitSphere d) (z : UnitSphere d) :
    dotSet (symmetrizeConfig ω) z = dotSet ω z ∪ Neg.neg '' dotSet ω z := by
  ext t; simp only [mem_dotSet_iff, Set.mem_union, Set.mem_image]
  constructor
  · rintro ⟨i, rfl⟩
    rw [symmetrizeConfig_apply]; split_ifs with hi
    · exact Or.inl ⟨⟨i.val, hi⟩, rfl⟩
    · refine Or.inr ⟨⟪(z : EuclideanSpace ℝ (Fin (d + 1))),
        (ω ⟨i.val - N, by omega⟩ : EuclideanSpace ℝ (Fin (d + 1)))⟫,
        ⟨⟨i.val - N, by omega⟩, rfl⟩, ?_⟩
      rw [coe_neg_sphere, inner_neg_right]
  · rintro (⟨j, rfl⟩ | ⟨_, ⟨j, rfl⟩, rfl⟩)
    · refine ⟨⟨j.val, by omega⟩, ?_⟩
      simp [symmetrizeConfig_apply, j.isLt]
    · refine ⟨⟨j.val + N, by omega⟩, ?_⟩
      simp [symmetrizeConfig_apply, show ¬(j.val + N < N) by omega, coe_neg_sphere,
        inner_neg_right]

/-- Symmetrizing a spherical `n`-design (`1 ≤ d`) yields a spherical `n`-design. -/
theorem isSphericalDesign_symmetrizeConfig {d n N : ℕ} (hd : 1 ≤ d)
    {ω : Fin N → UnitSphere d} (hω : IsSphericalDesign d n ω) :
    IsSphericalDesign d n (symmetrizeConfig ω) := by
  have hN : 1 ≤ N := hω.one_le_card
  rw [theorem_cd_i_iff_iv hd (by omega) (symmetrizeConfig ω)]
  intro q hq
  refine ⟨2 * (gegenbauerZeroCoeff d q * (N : ℝ)), fun y ↦ ?_⟩
  rw [← Equiv.sum_comp (finCongr (by omega : N + N = 2 * N)), Fin.sum_univ_add]
  have hleft : ∑ i : Fin N, q.eval ⟪(y : EuclideanSpace ℝ (Fin (d + 1))),
      (symmetrizeConfig ω (finCongr (by omega : N + N = 2 * N) (Fin.castAdd N i)) :
        EuclideanSpace ℝ (Fin (d + 1)))⟫ =
      ∑ i : Fin N, q.eval ⟪(y : EuclideanSpace ℝ (Fin (d + 1))),
        (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ :=
    Finset.sum_congr rfl fun i _ ↦ by
      simp [symmetrizeConfig_apply, i.isLt]
  have hright : ∑ i : Fin N, q.eval ⟪(y : EuclideanSpace ℝ (Fin (d + 1))),
      (symmetrizeConfig ω (finCongr (by omega : N + N = 2 * N) (Fin.natAdd N i)) :
        EuclideanSpace ℝ (Fin (d + 1)))⟫ =
      ∑ i : Fin N, q.eval ⟪((-y : UnitSphere d) : EuclideanSpace ℝ (Fin (d + 1))),
        (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ :=
    Finset.sum_congr rfl fun i _ ↦ by
      have hsub : (⟨N + i.val - N, by omega⟩ : Fin N) = i := Fin.ext (by dsimp; omega)
      simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd, symmetrizeConfig_apply,
        show ¬(N + i.val < N) by omega, ↓reduceDIte, hsub, coe_neg_sphere, inner_neg_right,
        inner_neg_left]
  rw [hleft, hright, isSphericalDesign_sum_eval_inner_eq hd hω hq y,
    isSphericalDesign_sum_eval_inner_eq hd hω hq (-y)]; ring

/-- **`Lemma \ref{symm}` (`main.tex` lines 538–543)**: if `ω` is an `m`-stiff configuration on
`S^d` (`m, d ≥ 1`) with no antipodal pair, then `ω` and `-ω` are disjoint, `symmetrizeConfig ω`
preserves injectivity and is `m`-stiff, and `dualConfig m (symmetrizeConfig ω) = dualConfig m ω`. -/
theorem lemma_symm {m d N : ℕ} {ω : Fin N → UnitSphere d} (hω : IsMStiff m ω)
    (hno : ∀ i j : Fin N, ω i ≠ -ω j) :
    Disjoint (Set.range ω) (Neg.neg '' Set.range ω) ∧
      (Function.Injective ω → Function.Injective (symmetrizeConfig ω)) ∧
      IsMStiff m (symmetrizeConfig ω) ∧
      dualConfig m (symmetrizeConfig ω) = dualConfig m ω := by
  have hd : 1 ≤ d := hω.one_le_dim
  have hm : 1 ≤ m := hω.one_le_order
  have hdisj : Disjoint (Set.range ω) (Neg.neg '' Set.range ω) := by
    rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨_, ⟨j, rfl⟩, hj⟩
    exact hno i j hj.symm
  have hdual : dualConfig m (symmetrizeConfig ω) = dualConfig m ω := by
    ext z; simp only [mem_dualConfig_iff]
    constructor
    · intro hz
      refine (Set.encard_le_encard ?_).trans hz
      rw [dotSet_symmetrizeConfig]; exact Set.subset_union_left
    · intro hz
      have hmt := (proposition_mtight hω ((mem_dualConfig_iff m ω z).mpr hz)).1
      have hneg_sub : Neg.neg '' dotSet ω z ⊆ dotSet ω z := by
        rw [hmt]; rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
        exact ⟨j.rev, by rw [sphereGegenbauerZero_eq_neg_rev hd m j.rev, Fin.rev_rev]⟩
      rw [dotSet_symmetrizeConfig, Set.union_eq_left.mpr hneg_sub]
      exact hz
  have hdes : IsSphericalDesign d (2 * m - 1) (symmetrizeConfig ω) :=
    isSphericalDesign_symmetrizeConfig hd hω.isSphericalDesign
  have hstiff : IsMStiff m (symmetrizeConfig ω) :=
    (isMStiff_iff m (symmetrizeConfig ω)).mpr
      ⟨hd, hm, hdes, hdual ▸ hω.dualConfig_nonempty⟩
  exact ⟨hdisj, fun hinj ↦ symmetrizeConfig_injective hinj hno, hstiff, hdual⟩

/-! ### 2. Symmetrized Higman–Sims (`hs200`) and McLaughlin (`mcl324`, `mcl224`) Codes -/

/-- **Symmetrized Higman–Sims configuration** `\overline{\omega}_{200} = \overline{\omega}_{100}
\cup (-\overline{\omega}_{100}) \subset S^{21}` (`main.tex` line 560). -/
def hs200 : Fin 200 → UnitSphere 21 := symmetrizeConfig hs100

/-- `hs200` is injective (`200` distinct points on `S^{21}`). -/
theorem hs200_injective : Function.Injective hs200 :=
  (lemma_symm hs100_isMStiff hs100_no_antipodal).2.1 hs100_injective

/-- `hs200` is `2`-stiff on `S^{21}`. -/
theorem hs200_isMStiff : IsMStiff 2 hs200 :=
  (lemma_symm hs100_isMStiff hs100_no_antipodal).2.2.1

/-- `dualConfig 2 hs200 = dualConfig 2 hs100`. -/
theorem dualConfig_hs200_eq : dualConfig 2 hs200 = dualConfig 2 hs100 :=
  (lemma_symm hs100_isMStiff hs100_no_antipodal).2.2.2

/-- `hs352` lies inside `dualConfig 2 hs200`. -/
theorem hs352_subset_dualConfig_hs200 : Set.range hs352 ⊆ dualConfig 2 hs200 :=
  dualConfig_hs200_eq.symm ▸ hs352_subset_dualConfig

/-- **Symmetrized `324`-point McLaughlin configuration** `\overline{\omega}_{324} =
\overline{\omega}_{162} \cup (-\overline{\omega}_{162}) \subset S^{20}` (`main.tex` line 570). -/
def mcl324 : Fin 324 → UnitSphere 20 := symmetrizeConfig mcl162

/-- **Symmetrized `224`-point McLaughlin configuration** `\overline{\omega}_{224} =
\overline{\omega}_{112} \cup (-\overline{\omega}_{112}) \subset S^{20}` (`main.tex` line 570). -/
def mcl224 : Fin 224 → UnitSphere 20 := symmetrizeConfig mcl112

/-- `mcl324` is injective (`324` distinct points on `S^{20}`). -/
theorem mcl324_injective : Function.Injective mcl324 :=
  (lemma_symm mcl162_isMStiff mcl162_no_antipodal).2.1 mcl162_injective

/-- `mcl224` is injective (`224` distinct points on `S^{20}`). -/
theorem mcl224_injective : Function.Injective mcl224 :=
  (lemma_symm mcl112_isMStiff mcl112_no_antipodal).2.1 mcl112_injective

/-- `mcl324` is `2`-stiff on `S^{20}`. -/
theorem mcl324_isMStiff : IsMStiff 2 mcl324 :=
  (lemma_symm mcl162_isMStiff mcl162_no_antipodal).2.2.1

/-- `mcl224` is `2`-stiff on `S^{20}`. -/
theorem mcl224_isMStiff : IsMStiff 2 mcl224 :=
  (lemma_symm mcl112_isMStiff mcl112_no_antipodal).2.2.1

/-- `dualConfig 2 mcl324 = dualConfig 2 mcl162`. -/
theorem dualConfig_mcl324_eq : dualConfig 2 mcl324 = dualConfig 2 mcl162 :=
  (lemma_symm mcl162_isMStiff mcl162_no_antipodal).2.2.2

/-- `dualConfig 2 mcl224 = dualConfig 2 mcl112`. -/
theorem dualConfig_mcl224_eq : dualConfig 2 mcl224 = dualConfig 2 mcl112 :=
  (lemma_symm mcl112_isMStiff mcl112_no_antipodal).2.2.2

/-- `mcl224` lies inside `dualConfig 2 mcl162`. -/
theorem mcl224_subset_dualConfig_mcl162 : Set.range mcl224 ⊆ dualConfig 2 mcl162 := by
  rw [mcl224, range_symmetrizeConfig]
  rintro x (hx | ⟨y, hy, rfl⟩)
  · exact mcl112_subset_dualConfig_mcl162 hx
  · exact (neg_mem_dualConfig_iff 2 mcl162 y).mpr (mcl112_subset_dualConfig_mcl162 hy)

/-- `mcl324` lies inside `dualConfig 2 mcl112`. -/
theorem mcl324_subset_dualConfig_mcl112 : Set.range mcl324 ⊆ dualConfig 2 mcl112 := by
  rw [mcl324, range_symmetrizeConfig]
  rintro x (hx | ⟨y, hy, rfl⟩)
  · exact mcl162_subset_dualConfig_mcl112 hx
  · exact (neg_mem_dualConfig_iff 2 mcl112 y).mpr (mcl162_subset_dualConfig_mcl112 hy)

/-- `mcl224` lies inside `dualConfig 2 mcl324`. -/
theorem mcl224_subset_dualConfig_mcl324 : Set.range mcl224 ⊆ dualConfig 2 mcl324 :=
  dualConfig_mcl324_eq.symm ▸ mcl224_subset_dualConfig_mcl162

/-- `mcl324` lies inside `dualConfig 2 mcl224`. -/
theorem mcl324_subset_dualConfig_mcl224 : Set.range mcl324 ⊆ dualConfig 2 mcl224 :=
  dualConfig_mcl224_eq.symm ▸ mcl324_subset_dualConfig_mcl112

/-! ### 3. `Proposition \ref{thsym}` on `S^{21}`, `S^{20}`, and `\widetilde{S}^{20}` -/

/-- **`Proposition \ref{thsym}` (`main.tex` lines 577–587)**: for any admissible potential `g`
with `g, g'` differentiable on `(-1, 1)` and `g''` convex on `(-1, 1)`:
1. every point of `hs352` minimizes `potential g hs200` on `S^{21}`;
2. every point of `mcl224` minimizes `potential g mcl324` on `S^{20}`;
3. every point of `mcl324` minimizes `potential g mcl224` on `S^{20}`. -/
theorem proposition_thsym {g : ℝ → EReal} (hg : IsAdmissiblePotential g)
    (hreg : ∀ k < 2,
      DifferentiableOn ℝ (iteratedDeriv k (fun s ↦ (g s).toReal)) (Set.Ioo (-1 : ℝ) 1))
    (hconv : ConvexOn ℝ (Set.Ioo (-1 : ℝ) 1)
      (iteratedDeriv 2 (fun s ↦ (g s).toReal))) :
    (∀ z ∈ Set.range hs352,
      IsMinOnSphere (potential g hs200) z ∧ infPotential g hs200 = potential g hs200 z) ∧
    (∀ z ∈ Set.range mcl224,
      IsMinOnSphere (potential g mcl324) z ∧ infPotential g mcl324 = potential g mcl324 z) ∧
    (∀ z ∈ Set.range mcl324,
      IsMinOnSphere (potential g mcl224) z ∧ infPotential g mcl224 = potential g mcl224 z) := by
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · exact (theorem_2m_sub_1 hs200_isMStiff hg hreg hconv).1 z (hs352_subset_dualConfig_hs200 hz)
  · exact (theorem_2m_sub_1 mcl324_isMStiff hg hreg hconv).1 z (mcl224_subset_dualConfig_mcl324 hz)
  · exact (theorem_2m_sub_1 mcl224_isMStiff hg hreg hconv).1 z (mcl324_subset_dualConfig_mcl224 hz)

/-- The `20`-sphere `\widetilde{S}^{20} := S^{21} \cap H` inside `UnitSphere 21`
(`main.tex` line 567). -/
def tildeS20 : Set (UnitSphere 21) :=
  {x : UnitSphere 21 | (x : EuclideanSpace ℝ (Fin 22)) ∈ mclHyperplane}

/-- Definitional unfolding of `tildeS20`. -/
theorem tildeS20_def :
    tildeS20 = {x : UnitSphere 21 | (x : EuclideanSpace ℝ (Fin 22)) ∈ mclHyperplane} := by rfl

/-- Membership characterization for `tildeS20`. -/
@[simp, grind =]
theorem mem_tildeS20_iff (x : UnitSphere 21) :
    x ∈ tildeS20 ↔ (x : EuclideanSpace ℝ (Fin 22)) ∈ mclHyperplane := by rfl

/-- Symmetrized `324`-point McLaughlin configuration realized on `\widetilde{S}^{20}`. -/
def mcl324OnH : Fin 324 → UnitSphere 21 := symmetrizeConfig mcl162OnH

/-- Symmetrized `224`-point McLaughlin configuration realized on `\widetilde{S}^{20}`. -/
def mcl224OnH : Fin 224 → UnitSphere 21 := symmetrizeConfig mcl112OnH

/-- Every point of `mcl324OnH` lies in `\widetilde{S}^{20}`. -/
theorem mcl324OnH_mem_tildeS20 (i : Fin 324) : mcl324OnH i ∈ tildeS20 := by
  rw [mem_tildeS20_iff, mcl324OnH, symmetrizeConfig_apply]; split_ifs
  · exact mcl162OnH_mem_hyperplane _
  · rw [coe_neg_sphere]; exact mclHyperplane.neg_mem (mcl162OnH_mem_hyperplane _)

/-- Every point of `mcl224OnH` lies in `\widetilde{S}^{20}`. -/
theorem mcl224OnH_mem_tildeS20 (i : Fin 224) : mcl224OnH i ∈ tildeS20 := by
  rw [mem_tildeS20_iff, mcl224OnH, symmetrizeConfig_apply]; split_ifs
  · exact mcl112OnH_mem_hyperplane _
  · rw [coe_neg_sphere]; exact mclHyperplane.neg_mem (mcl112OnH_mem_hyperplane _)

private def tildeS20ToSphere20 (x : UnitSphere 21) (hx : x ∈ tildeS20) : UnitSphere 20 :=
  ⟨mclHyperplaneEquiv ⟨x, (mem_tildeS20_iff x).mp hx⟩, by
    rw [mem_sphere_zero_iff_norm, mclHyperplaneEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.mp x.2⟩

private theorem tildeS20ToSphere20_mcl324OnH (i : Fin 324) :
    tildeS20ToSphere20 (mcl324OnH i) (mcl324OnH_mem_tildeS20 i) = mcl324 i := by
  apply Subtype.ext
  change mclHyperplaneEquiv ⟨mcl324OnH i, _⟩ = (mcl324 i : EuclideanSpace ℝ (Fin 21))
  simp only [mcl324OnH, mcl324, symmetrizeConfig_apply]
  split_ifs
  · exact (mcl162_coe _).symm
  · have hneg : (⟨(-mcl162OnH ⟨i.val - 162, by omega⟩ : UnitSphere 21),
        by rw [coe_neg_sphere]; exact mclHyperplane.neg_mem (mcl162OnH_mem_hyperplane _)⟩ :
        mclHyperplane) = -⟨mcl162OnH ⟨i.val - 162, by omega⟩, mcl162OnH_mem_hyperplane _⟩ :=
      Subtype.ext (by simp [coe_neg_sphere])
    rw [hneg, map_neg, coe_neg_sphere, mcl162_coe]

private theorem tildeS20ToSphere20_mcl224OnH (i : Fin 224) :
    tildeS20ToSphere20 (mcl224OnH i) (mcl224OnH_mem_tildeS20 i) = mcl224 i := by
  apply Subtype.ext
  change mclHyperplaneEquiv ⟨mcl224OnH i, _⟩ = (mcl224 i : EuclideanSpace ℝ (Fin 21))
  simp only [mcl224OnH, mcl224, symmetrizeConfig_apply]
  split_ifs
  · exact (mcl112_coe _).symm
  · have hneg : (⟨(-mcl112OnH ⟨i.val - 112, by omega⟩ : UnitSphere 21),
        by rw [coe_neg_sphere]; exact mclHyperplane.neg_mem (mcl112OnH_mem_hyperplane _)⟩ :
        mclHyperplane) = -⟨mcl112OnH ⟨i.val - 112, by omega⟩, mcl112OnH_mem_hyperplane _⟩ :=
      Subtype.ext (by simp [coe_neg_sphere])
    rw [hneg, map_neg, coe_neg_sphere, mcl112_coe]

private theorem potential_mcl324OnH_eq (g : ℝ → EReal) {x : UnitSphere 21} (hx : x ∈ tildeS20) :
    potential g mcl324OnH x = potential g mcl324 (tildeS20ToSphere20 x hx) := by
  simp only [potential_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [← tildeS20ToSphere20_mcl324OnH i]
  exact (mclHyperplaneEquiv.inner_map_map ⟨x, (mem_tildeS20_iff x).mp hx⟩
    ⟨mcl324OnH i, (mem_tildeS20_iff _).mp (mcl324OnH_mem_tildeS20 i)⟩).symm

private theorem potential_mcl224OnH_eq (g : ℝ → EReal) {x : UnitSphere 21} (hx : x ∈ tildeS20) :
    potential g mcl224OnH x = potential g mcl224 (tildeS20ToSphere20 x hx) := by
  simp only [potential_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [← tildeS20ToSphere20_mcl224OnH i]
  exact (mclHyperplaneEquiv.inner_map_map ⟨x, (mem_tildeS20_iff x).mp hx⟩
    ⟨mcl224OnH i, (mem_tildeS20_iff _).mp (mcl224OnH_mem_tildeS20 i)⟩).symm

/-- **`Proposition \ref{thsym}` (ii)–(iii) directly on `\widetilde{S}^{20} = S^{21} \cap H`**:
for any admissible potential `g` with `g, g'` differentiable on `(-1, 1)` and `g''` convex on
`(-1, 1)`, every point of `mcl224OnH` minimizes `potential g mcl324OnH` over `\widetilde{S}^{20}`
and every point of `mcl324OnH` minimizes `potential g mcl224OnH` over `\widetilde{S}^{20}`. -/
theorem proposition_thsym_tildeS20 {g : ℝ → EReal} (hg : IsAdmissiblePotential g)
    (hreg : ∀ k < 2,
      DifferentiableOn ℝ (iteratedDeriv k (fun s ↦ (g s).toReal)) (Set.Ioo (-1 : ℝ) 1))
    (hconv : ConvexOn ℝ (Set.Ioo (-1 : ℝ) 1)
      (iteratedDeriv 2 (fun s ↦ (g s).toReal))) :
    (∀ z ∈ Set.range mcl224OnH, ∀ y ∈ tildeS20,
      potential g mcl324OnH z ≤ potential g mcl324OnH y) ∧
    (∀ z ∈ Set.range mcl324OnH, ∀ y ∈ tildeS20,
      potential g mcl224OnH z ≤ potential g mcl224OnH y) := by
  have hmain := proposition_thsym hg hreg hconv
  refine ⟨?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ y hy
    rw [potential_mcl324OnH_eq g (mcl224OnH_mem_tildeS20 i), potential_mcl324OnH_eq g hy,
      tildeS20ToSphere20_mcl224OnH i]
    exact (isMinOnSphere_iff _ _).mp (hmain.2.1 (mcl224 i) ⟨i, rfl⟩).1 _
  · rintro _ ⟨i, rfl⟩ y hy
    rw [potential_mcl224OnH_eq g (mcl324OnH_mem_tildeS20 i), potential_mcl224OnH_eq g hy,
      tildeS20ToSphere20_mcl324OnH i]
    exact (isMinOnSphere_iff _ _).mp (hmain.2.2 (mcl324 i) ⟨i, rfl⟩).1 _

end Papers.arxiv_2301_06623

end
