module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Cassandra Marcussen, "Uniformity
   Testing over Hypergrids with Subcube Conditioning", arXiv:2302.09013 (v1),
   https://arxiv.org/abs/2302.09013. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09013.QueryModel

/-!
# Total Variation Subcube Decomposition and Hypergrid Graph Orientations

Projection-conditioning total variation inequality and edge-weighted hypergrid orientation
constructions for Xi Chen and Cassandra Marcussen, *"Uniformity Testing over Hypergrids with
Subcube Conditioning"* (`arXiv:2302.09013v1`), Section 1.2, Section 4.1, Section 4.5, and
Appendix A:

- **Subcube TV decomposition**: deterministic subset inequality `tvDistUniform_le_proj_add_cond`
  and Bernoulli random-restriction inequality `lemma1_4`.
- **Edge weights and partition**: `edgeWeight`, `isZeroEdge`, `isUnevenEdge`, `isEvenEdge`,
  `isScaleEdge`, and unique scale assignment `existsUnique_scale_of_isEvenEdge`.
- **Greedy max-degree peeling order**: `greedyPeelOrder` and `greedyPeelOrder_deg_le`.
- **Directed orientations**: `unevenDigraph` ($G^{[u]}$), `zeroDigraph` ($G^{[z]}$),
  `scaleCleanGraph` ($\mathcal{H}^{[\kappa]}$), `scaleDigraph` ($G^{[\kappa]}$),
  `remDigraph` ($G^{[r]}$), `nonZeroDigraph` ($G'$), and `fullOrientation` ($G$), with pairwise
  disjointness and `isOrientationOf_fullOrientation`.
- **Structural degree and ratio bounds**: bounded incoming arcs `lemma3_4`, squared relative
  difference outdegree bound `lemma3_5`, and scale-edge probability ratio bound
  `prob_le_mul_of_scaleDigraph_adj`.

## Main declarations

- `Papers.arxiv_2302_09013.tvDistUniform_le_proj_add_cond`,
  `Papers.arxiv_2302_09013.lemma1_4`
- `Papers.arxiv_2302_09013.edgeWeight`, `Papers.arxiv_2302_09013.isZeroEdge`,
  `Papers.arxiv_2302_09013.isUnevenEdge`, `Papers.arxiv_2302_09013.isEvenEdge`,
  `Papers.arxiv_2302_09013.isScaleEdge`,
  `Papers.arxiv_2302_09013.existsUnique_scale_of_isEvenEdge`
- `Papers.arxiv_2302_09013.greedyPeelOrder`, `Papers.arxiv_2302_09013.greedyPeelOrder_deg_le`
- `Papers.arxiv_2302_09013.unevenDigraph`, `Papers.arxiv_2302_09013.zeroDigraph`,
  `Papers.arxiv_2302_09013.hasUnevenOutAlong`, `Papers.arxiv_2302_09013.scaleCleanGraph`,
  `Papers.arxiv_2302_09013.scaleDigraph`, `Papers.arxiv_2302_09013.remDigraph`,
  `Papers.arxiv_2302_09013.nonZeroDigraph`, `Papers.arxiv_2302_09013.fullOrientation`,
  `Papers.arxiv_2302_09013.isOrientationOf_fullOrientation`
- `Papers.arxiv_2302_09013.lemma3_4`, `Papers.arxiv_2302_09013.lemma3_5`,
  `Papers.arxiv_2302_09013.prob_le_mul_of_scaleDigraph_adj`

## Source correspondence

- `\label{Lemma1.4}` (`main.tex:216-219`, proved in `main.tex:1531-1545`):
  `tvDistUniform_le_proj_add_cond`, `tvDistUniform_le_proj_add_expect_mkRestriction`, `lemma1_4`
- Section 4.1 (`main.tex:796-856, 919`): `edgeWeight`, `isZeroEdge`, `isUnevenEdge`,
  `isEvenEdge`, `isScaleEdge`, `unevenDigraph`, `zeroDigraph`, `scaleCleanGraph`,
  `greedyPeelOrder`, `scaleDigraph`, `remDigraph`, `nonZeroDigraph`, `fullOrientation`
- `\label{Lemma3.4}` (`main.tex:846-854`): `lemma3_4`
- `\label{Lemma3.5}` (`main.tex:927-951`): `lemma3_5_finset`, `lemma3_5`
- Section 4.5 (`main.tex:1360-1363`): `prob_le_mul_of_scaleDigraph_adj`

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2302_09013

open Finset ProbabilityTheory
open scoped BigOperators

/-! ### 1. Projection-conditioning decomposition of total variation distance -/

section SubcubeTVDecomposition

private def splitHypergridEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    (S : Finset ι) :
    Hypergrid (fun j : (Sᶜ : Finset ι) ↦ m j.1) × Hypergrid (fun i : S ↦ m i.1) ≃
      Hypergrid m where
  toFun p i := if h : i ∈ S then p.2 ⟨i, h⟩ else p.1 ⟨i, Finset.mem_compl.mpr h⟩
  invFun x := (fun j ↦ x j.1, fun i ↦ x i.1)
  left_inv p := by
    ext j
    · have hj : j.1 ∉ S := Finset.mem_compl.mp j.2
      simp [hj]
    · simp [j.2]
  right_inv x := by
    ext i
    by_cases hi : i ∈ S <;> simp [hi]

private def starsComplEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    (S : Finset ι) (u : Hypergrid (fun j : (Sᶜ : Finset ι) ↦ m j.1)) :
    Hypergrid (fun i : stars (restrictionOfCompl S u) ↦ m i.1) ≃
      Hypergrid (fun i : S ↦ m i.1) where
  toFun v i := v ⟨i.1, (stars_restrictionOfCompl S u).symm ▸ i.2⟩
  invFun w i := w ⟨i.1, Eq.mp (congrArg (i.1 ∈ ·) (stars_restrictionOfCompl S u)) i.2⟩
  left_inv v := by ext i; rfl
  right_inv w := by ext i; rfl

private lemma extendRestriction_restrictionOfCompl_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} (S : Finset ι) (u : Hypergrid (fun j : (Sᶜ : Finset ι) ↦ m j.1))
    (v : Hypergrid (fun i : stars (restrictionOfCompl S u) ↦ m i.1)) :
    extendRestriction (restrictionOfCompl S u) v =
      splitHypergridEquiv S (u, starsComplEquiv S u v) := by
  ext i
  change extendRestriction (restrictionOfCompl S u) v i =
    if h : i ∈ S then starsComplEquiv S u v ⟨i, h⟩ else u ⟨i, Finset.mem_compl.mpr h⟩
  by_cases hi : i ∈ S
  · have hite : (if h : i ∈ S then starsComplEquiv S u v ⟨i, h⟩
        else u ⟨i, Finset.mem_compl.mpr h⟩) = starsComplEquiv S u v ⟨i, hi⟩ := by
      simp [hi]
    rw [hite]
    have his : i ∈ stars (restrictionOfCompl S u) := (stars_restrictionOfCompl S u).symm ▸ hi
    exact extendRestriction_mem_stars (restrictionOfCompl S u) v ⟨i, his⟩
  · have hite : (if h : i ∈ S then starsComplEquiv S u v ⟨i, h⟩
        else u ⟨i, Finset.mem_compl.mpr h⟩) = u ⟨i, Finset.mem_compl.mpr hi⟩ := by
      simp [hi]
    rw [hite]
    have hsome : restrictionOfCompl S u i = some (u ⟨i, Finset.mem_compl.mpr hi⟩) := by
      simp [restrictionOfCompl_def, hi]
    exact extendRestriction_eq_some (restrictionOfCompl S u) v hsome

/-- The marginal mass of `projPMF Sᶜ p` at `u` equals `subgridMass p (restrictionOfCompl S u)`. -/
lemma toProbDist_projPMF_compl_eq_subgridMass {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) (S : Finset ι)
    (u : Hypergrid (fun j : (Sᶜ : Finset ι) ↦ m j.1)) :
    (projPMF Sᶜ p).toProbDist u = subgridMass p (restrictionOfCompl S u) := by
  rw [toProbDist_projPMF, subgridMass_def]
  symm
  refine Finset.sum_bij (fun v _ ↦ extendRestriction (restrictionOfCompl S u) v) ?_ ?_ ?_ ?_
  · intro v _
    simp only [mem_filter, mem_univ, true_and]
    ext ⟨j, hj⟩
    have hjS : j ∉ S := Finset.mem_compl.mp hj
    have hsome : restrictionOfCompl S u j = some (u ⟨j, hj⟩) := by
      simp [restrictionOfCompl_def, hjS]
    exact extendRestriction_eq_some (restrictionOfCompl S u) v hsome
  · intro _ _ _ _ heq
    exact extendRestriction_injective (restrictionOfCompl S u) heq
  · intro x hx
    rw [mem_filter] at hx
    refine ⟨fun i ↦ x i.1, mem_univ _, ?_⟩
    apply extendRestriction_proj
    rw [matchesRestriction_iff]
    intro j a h
    rw [restrictionOfCompl_def] at h
    dsimp only at h
    by_cases hj : j ∈ S
    · simp [hj] at h
    · simp only [hj, ↓reduceDIte, Option.some.injEq] at h
      exact (congrFun hx.2 ⟨j, Finset.mem_compl.mpr hj⟩).trans h
  · intro _ _; rfl

/-- Product factorization of `p` into its marginal on `Sᶜ` and subcube-conditioned law on `S`. -/
lemma toProbDist_extendRestriction_restrictionOfCompl {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) (S : Finset ι)
    (u : Hypergrid (fun j : (Sᶜ : Finset ι) ↦ m j.1))
    (v : Hypergrid (fun i : stars (restrictionOfCompl S u) ↦ m i.1)) :
    p.toProbDist (extendRestriction (restrictionOfCompl S u) v) =
      (projPMF Sᶜ p).toProbDist u * (condPMF p (restrictionOfCompl S u)).toProbDist v := by
  rw [toProbDist_projPMF_compl_eq_subgridMass]
  by_cases h0 : subgridMass p (restrictionOfCompl S u) = 0
  · have hsum := h0
    rw [subgridMass_def] at hsum
    have hv0 : p.toProbDist (extendRestriction (restrictionOfCompl S u) v) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ p.toProbDist_nonneg _)).mp hsum v (mem_univ v)
    rw [hv0, h0, zero_mul]
  · have hpos : 0 < subgridMass p (restrictionOfCompl S u) :=
      lt_of_le_of_ne (subgridMass_nonneg p _) (Ne.symm h0)
    rw [toProbDist_condPMF_of_pos p hpos v, mul_div_cancel₀ _ h0]

/-- Expectation of `f (restrictionOfCompl S u)` over `u ~ projPMF Sᶜ p` equals expectation of
`f (mkRestriction S x)` over `x ~ p`. -/
lemma expectPMF_projPMF_restrictionOfCompl {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) (S : Finset ι) (f : Restriction m → ℝ) :
    expectPMF (projPMF Sᶜ p) (fun u ↦ f (restrictionOfCompl S u)) =
      expectPMF p (fun x ↦ f (mkRestriction S x)) := by
  rw [projPMF_def, expectPMF_map, expectPMF_def, expectPMF_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [restrictionOfCompl_proj]

/-- Deterministic subcube decomposition of total variation distance from uniform for any fixed
subset of free coordinates `S : Finset ι`. -/
theorem tvDistUniform_le_proj_add_cond {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) (S : Finset ι) :
    tvDistUniform p ≤
      tvDistUniform (projPMF Sᶜ p) +
        expectPMF (projPMF Sᶜ p) (fun u ↦ tvDistUniform (condPMF p (restrictionOfCompl S u))) := by
  let U := uniformPMF (Hypergrid m)
  let USc := uniformPMF (Hypergrid (fun j : (Sᶜ : Finset ι) ↦ m j.1))
  let US (u : Hypergrid (fun j : (Sᶜ : Finset ι) ↦ m j.1)) :=
    uniformPMF (Hypergrid (fun i : stars (restrictionOfCompl S u) ↦ m i.1))
  have hU_fact (u : Hypergrid (fun j : (Sᶜ : Finset ι) ↦ m j.1))
      (v : Hypergrid (fun i : stars (restrictionOfCompl S u) ↦ m i.1)) :
      U.toProbDist (extendRestriction (restrictionOfCompl S u) v) =
        USc.toProbDist u * (US u).toProbDist v := by
    have h := toProbDist_extendRestriction_restrictionOfCompl U S u v
    rwa [projPMF_uniform, condPMF_uniform] at h
  have hsum_eq : ∑ x : Hypergrid m, |p.toProbDist x - U.toProbDist x| =
      ∑ u : Hypergrid (fun j : (Sᶜ : Finset ι) ↦ m j.1),
        ∑ v : Hypergrid (fun i : stars (restrictionOfCompl S u) ↦ m i.1),
          |(projPMF Sᶜ p).toProbDist u * (condPMF p (restrictionOfCompl S u)).toProbDist v -
            USc.toProbDist u * (US u).toProbDist v| := by
    rw [← (splitHypergridEquiv (m := m) S).sum_comp
      (fun x ↦ |p.toProbDist x - U.toProbDist x|), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← (starsComplEquiv S u).sum_comp]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← extendRestriction_restrictionOfCompl_eq, toProbDist_extendRestriction_restrictionOfCompl,
      hU_fact]
  have hbound : ∑ x : Hypergrid m, |p.toProbDist x - U.toProbDist x| ≤
      ∑ u : Hypergrid (fun j : (Sᶜ : Finset ι) ↦ m j.1),
        (|(projPMF Sᶜ p).toProbDist u - USc.toProbDist u| +
          (projPMF Sᶜ p).toProbDist u *
            ∑ v : Hypergrid (fun i : stars (restrictionOfCompl S u) ↦ m i.1),
              |(condPMF p (restrictionOfCompl S u)).toProbDist v - (US u).toProbDist v|) := by
    rw [hsum_eq]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    have hp_nn : 0 ≤ (projPMF Sᶜ p).toProbDist u := (projPMF Sᶜ p).toProbDist_nonneg u
    calc ∑ v, |(projPMF Sᶜ p).toProbDist u * (condPMF p (restrictionOfCompl S u)).toProbDist v -
            USc.toProbDist u * (US u).toProbDist v|
        ≤ ∑ v, (|(projPMF Sᶜ p).toProbDist u - USc.toProbDist u| * (US u).toProbDist v +
            (projPMF Sᶜ p).toProbDist u *
              |(condPMF p (restrictionOfCompl S u)).toProbDist v - (US u).toProbDist v|) := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          have hsp :
              (projPMF Sᶜ p).toProbDist u * (condPMF p (restrictionOfCompl S u)).toProbDist v -
                USc.toProbDist u * (US u).toProbDist v =
              ((projPMF Sᶜ p).toProbDist u - USc.toProbDist u) * (US u).toProbDist v +
                (projPMF Sᶜ p).toProbDist u *
                  ((condPMF p (restrictionOfCompl S u)).toProbDist v - (US u).toProbDist v) := by
            ring
          rw [hsp]
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_of_nonneg ((US u).toProbDist_nonneg v), abs_mul, abs_of_nonneg hp_nn]
      _ = |(projPMF Sᶜ p).toProbDist u - USc.toProbDist u| * (∑ v, (US u).toProbDist v) +
            (projPMF Sᶜ p).toProbDist u *
              ∑ v, |(condPMF p (restrictionOfCompl S u)).toProbDist v - (US u).toProbDist v| := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = |(projPMF Sᶜ p).toProbDist u - USc.toProbDist u| +
            (projPMF Sᶜ p).toProbDist u *
              ∑ v, |(condPMF p (restrictionOfCompl S u)).toProbDist v - (US u).toProbDist v| := by
          rw [(US u).isProbDist_toProbDist.sum_eq_one, mul_one]
  rw [tvDistUniform_def, tvDistPMF_def, tvDistUniform_def, tvDistPMF_def, expectPMF_def]
  have hmul := mul_le_mul_of_nonneg_left hbound (by norm_num : (0 : ℝ) ≤ 1 / 2)
  refine hmul.trans_eq ?_
  rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [tvDistUniform_def, tvDistPMF_def]
  ring

/-- Deterministic subcube decomposition of `tvDistUniform p` written via `mkRestriction S x`. -/
theorem tvDistUniform_le_proj_add_expect_mkRestriction {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) (S : Finset ι) :
    tvDistUniform p ≤
      tvDistUniform (projPMF Sᶜ p) +
        expectPMF p (fun x ↦ tvDistUniform (condPMF p (mkRestriction S x))) := by
  rw [← expectPMF_projPMF_restrictionOfCompl p S (fun ρ ↦ tvDistUniform (condPMF p ρ))]
  exact tvDistUniform_le_proj_add_cond p S

/-- Subcube random-restriction decomposition of total variation distance from the uniform
distribution over `Hypergrid m` under a $\sigma$-Bernoulli random restriction. -/
theorem lemma1_4 {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    tvDistUniform p ≤
      expectPMF (bernoulliSubsetPMF σ hσ0 hσ1) (fun S ↦ tvDistUniform (projPMF Sᶜ p)) +
        expectPMF (randRestrictionPMF σ hσ0 hσ1 p) (fun ρ ↦ tvDistUniform (condPMF p ρ)) := by
  have hconst : tvDistUniform p =
      expectPMF (bernoulliSubsetPMF (ι := ι) σ hσ0 hσ1) (fun _ ↦ tvDistUniform p) :=
    (expectPMF_const _ _).symm
  rw [hconst, randRestrictionPMF_def, expectPMF_bind]
  simp_rw [expectPMF_map, ← expectPMF_add]
  exact expectPMF_mono _ (fun S ↦ tvDistUniform_le_proj_add_expect_mkRestriction p S)

end SubcubeTVDecomposition

/-! ### 2. Edge weights and zero / uneven / even / scale edge predicates -/

section EdgeWeightsAndPredicates

/-- Normalized relative weight $|\ell(x) - \ell(y)| / \max\{\ell(x), \ell(y)\}$ of a pair of
hypergrid vertices (defaulting to $0$ when $\ell(x) = \ell(y) = 0$). -/
noncomputable def edgeWeight {ι_K : Type*} {K : ι_K → ℕ}
    (ℓ : PMF (Hypergrid K)) (x y : Hypergrid K) : ℝ :=
  |ℓ.toProbDist x - ℓ.toProbDist y| / max (ℓ.toProbDist x) (ℓ.toProbDist y)

lemma edgeWeight_def {ι_K : Type*} {K : ι_K → ℕ}
    (ℓ : PMF (Hypergrid K)) (x y : Hypergrid K) :
    edgeWeight ℓ x y =
      |ℓ.toProbDist x - ℓ.toProbDist y| / max (ℓ.toProbDist x) (ℓ.toProbDist y) := by rfl

lemma edgeWeight_comm {ι_K : Type*} {K : ι_K → ℕ}
    (ℓ : PMF (Hypergrid K)) (x y : Hypergrid K) :
    edgeWeight ℓ x y = edgeWeight ℓ y x := by
  rw [edgeWeight_def, edgeWeight_def, abs_sub_comm, max_comm]

@[simp]
lemma edgeWeight_self {ι_K : Type*} {K : ι_K → ℕ}
    (ℓ : PMF (Hypergrid K)) (x : Hypergrid K) :
    edgeWeight ℓ x x = 0 := by
  simp [edgeWeight_def]

lemma edgeWeight_nonneg {ι_K : Type*} {K : ι_K → ℕ}
    (ℓ : PMF (Hypergrid K)) (x y : Hypergrid K) : 0 ≤ edgeWeight ℓ x y :=
  div_nonneg (abs_nonneg _) (le_trans (ℓ.toProbDist_nonneg x) (le_max_left _ _))

lemma edgeWeight_pos_of_ne {ι_K : Type*} {K : ι_K → ℕ}
    (ℓ : PMF (Hypergrid K)) {x y : Hypergrid K} (hne : ℓ.toProbDist x ≠ ℓ.toProbDist y) :
    0 < edgeWeight ℓ x y := by
  rw [edgeWeight_def]
  have hden : 0 < max (ℓ.toProbDist x) (ℓ.toProbDist y) := by
    rcases ne_iff_lt_or_gt.mp hne with hlt | hgt
    · exact lt_of_le_of_lt (ℓ.toProbDist_nonneg x) (lt_of_lt_of_le hlt (le_max_right _ _))
    · exact lt_of_le_of_lt (ℓ.toProbDist_nonneg y) (lt_of_lt_of_le hgt (le_max_left _ _))
  exact div_pos (abs_sub_pos.mpr hne) hden

/-- Predicate that $\{x, y\}$ is a zero edge of `hypergridGraph K` ($\ell(x) = \ell(y)$). -/
def isZeroEdge {ι_K : Type*} {K : ι_K → ℕ}
    (ℓ : PMF (Hypergrid K)) (x y : Hypergrid K) : Prop :=
  (hypergridGraph K).Adj x y ∧ ℓ.toProbDist x = ℓ.toProbDist y

lemma isZeroEdge_iff {ι_K : Type*} {K : ι_K → ℕ}
    {ℓ : PMF (Hypergrid K)} {x y : Hypergrid K} :
    isZeroEdge ℓ x y ↔ (hypergridGraph K).Adj x y ∧ ℓ.toProbDist x = ℓ.toProbDist y := by rfl

lemma isZeroEdge_symm {ι_K : Type*} {K : ι_K → ℕ}
    {ℓ : PMF (Hypergrid K)} {x y : Hypergrid K} (h : isZeroEdge ℓ x y) :
    isZeroEdge ℓ y x :=
  ⟨h.1.symm, h.2.symm⟩

/-- Predicate that $\{x, y\}$ is an uneven edge of `hypergridGraph K` with weight
$\ge m_{\max} / (m_{\max} + 1)$. -/
def isUnevenEdge {ι_K : Type*} {K : ι_K → ℕ}
    (m_max : ℕ) (ℓ : PMF (Hypergrid K)) (x y : Hypergrid K) : Prop :=
  (hypergridGraph K).Adj x y ∧ ℓ.toProbDist x ≠ ℓ.toProbDist y ∧
    (m_max : ℝ) / ((m_max : ℝ) + 1) ≤ edgeWeight ℓ x y

lemma isUnevenEdge_iff {ι_K : Type*} {K : ι_K → ℕ}
    {m_max : ℕ} {ℓ : PMF (Hypergrid K)} {x y : Hypergrid K} :
    isUnevenEdge m_max ℓ x y ↔
      (hypergridGraph K).Adj x y ∧ ℓ.toProbDist x ≠ ℓ.toProbDist y ∧
        (m_max : ℝ) / ((m_max : ℝ) + 1) ≤ edgeWeight ℓ x y := by rfl

lemma isUnevenEdge_symm {ι_K : Type*} {K : ι_K → ℕ}
    {m_max : ℕ} {ℓ : PMF (Hypergrid K)} {x y : Hypergrid K} (h : isUnevenEdge m_max ℓ x y) :
    isUnevenEdge m_max ℓ y x :=
  ⟨h.1.symm, h.2.1.symm, by rw [edgeWeight_comm]; exact h.2.2⟩

/-- Predicate that $\{x, y\}$ is an even edge of `hypergridGraph K` with $\ell(x) \ne \ell(y)$
and weight $< m_{\max} / (m_{\max} + 1)$. -/
def isEvenEdge {ι_K : Type*} {K : ι_K → ℕ}
    (m_max : ℕ) (ℓ : PMF (Hypergrid K)) (x y : Hypergrid K) : Prop :=
  (hypergridGraph K).Adj x y ∧ ℓ.toProbDist x ≠ ℓ.toProbDist y ∧
    edgeWeight ℓ x y < (m_max : ℝ) / ((m_max : ℝ) + 1)

lemma isEvenEdge_iff {ι_K : Type*} {K : ι_K → ℕ}
    {m_max : ℕ} {ℓ : PMF (Hypergrid K)} {x y : Hypergrid K} :
    isEvenEdge m_max ℓ x y ↔
      (hypergridGraph K).Adj x y ∧ ℓ.toProbDist x ≠ ℓ.toProbDist y ∧
        edgeWeight ℓ x y < (m_max : ℝ) / ((m_max : ℝ) + 1) := by rfl

lemma isEvenEdge_symm {ι_K : Type*} {K : ι_K → ℕ}
    {m_max : ℕ} {ℓ : PMF (Hypergrid K)} {x y : Hypergrid K} (h : isEvenEdge m_max ℓ x y) :
    isEvenEdge m_max ℓ y x :=
  ⟨h.1.symm, h.2.1.symm, by rw [edgeWeight_comm]; exact h.2.2⟩

/-- Both endpoints of an even edge have strictly positive probability mass under `ℓ`. -/
lemma pos_of_isEvenEdge {ι_K : Type*} {K : ι_K → ℕ}
    {m_max : ℕ} {ℓ : PMF (Hypergrid K)} {x y : Hypergrid K} (h : isEvenEdge m_max ℓ x y) :
    0 < ℓ.toProbDist x ∧ 0 < ℓ.toProbDist y := by
  have hw_lt : edgeWeight ℓ x y < 1 :=
    h.2.2.trans ((div_lt_one (by positivity)).mpr (by linarith))
  have hleft : ∀ {u v : Hypergrid K}, ℓ.toProbDist u ≠ ℓ.toProbDist v →
      edgeWeight ℓ u v < 1 → 0 < ℓ.toProbDist u := by
    intro u v hne hw
    rcases (ℓ.toProbDist_nonneg u).eq_or_lt with hu0 | hupos
    · exfalso
      have hvpos : 0 < ℓ.toProbDist v :=
        lt_of_le_of_ne (ℓ.toProbDist_nonneg v) (by rw [hu0]; exact hne)
      rw [edgeWeight_def, ← hu0, zero_sub, abs_neg, abs_of_pos hvpos,
        max_eq_right hvpos.le, div_self hvpos.ne'] at hw
      exact lt_irrefl _ hw
    · exact hupos
  exact ⟨hleft h.2.1 hw_lt, hleft h.2.1.symm (by rwa [edgeWeight_comm])⟩

/-- Predicate that $\{x, y\}$ is an even edge at scale $\kappa \ge 1$, meaning
$m_{\max}^{-\kappa} < w(\{x, y\}) \le m_{\max}^{-\kappa + 1}$. -/
def isScaleEdge {ι_K : Type*} {K : ι_K → ℕ}
    (m_max : ℕ) (ℓ : PMF (Hypergrid K)) (κ : ℕ) (x y : Hypergrid K) : Prop :=
  1 ≤ κ ∧ isEvenEdge m_max ℓ x y ∧
    (m_max : ℝ) ^ (-(κ : ℤ)) < edgeWeight ℓ x y ∧
    edgeWeight ℓ x y ≤ (m_max : ℝ) ^ (-(κ : ℤ) + 1)

lemma isScaleEdge_iff {ι_K : Type*} {K : ι_K → ℕ}
    {m_max : ℕ} {ℓ : PMF (Hypergrid K)} {κ : ℕ} {x y : Hypergrid K} :
    isScaleEdge m_max ℓ κ x y ↔
      1 ≤ κ ∧ isEvenEdge m_max ℓ x y ∧
        (m_max : ℝ) ^ (-(κ : ℤ)) < edgeWeight ℓ x y ∧
        edgeWeight ℓ x y ≤ (m_max : ℝ) ^ (-(κ : ℤ) + 1) := by rfl

lemma isScaleEdge_symm {ι_K : Type*} {K : ι_K → ℕ}
    {m_max : ℕ} {ℓ : PMF (Hypergrid K)} {κ : ℕ} {x y : Hypergrid K}
    (h : isScaleEdge m_max ℓ κ x y) :
    isScaleEdge m_max ℓ κ y x :=
  ⟨h.1, isEvenEdge_symm h.2.1, by rw [edgeWeight_comm]; exact h.2.2.1,
    by rw [edgeWeight_comm]; exact h.2.2.2⟩

/-- Scale intervals $(m_{\max}^{-\kappa}, m_{\max}^{-\kappa + 1}]$ are pairwise disjoint across
all $\kappa \ge 1$. -/
lemma scale_eq_of_isScaleEdge {ι_K : Type*} {K : ι_K → ℕ}
    {m_max : ℕ} {ℓ : PMF (Hypergrid K)} {κ₁ κ₂ : ℕ} {x y : Hypergrid K}
    (h₁ : isScaleEdge m_max ℓ κ₁ x y) (h₂ : isScaleEdge m_max ℓ κ₂ x y) :
    κ₁ = κ₂ := by
  have haux : ∀ {a b : ℕ}, isScaleEdge m_max ℓ a x y → isScaleEdge m_max ℓ b x y →
      a < b → False := by
    intro a b ha hb hlt
    have ha1 : 1 ≤ a := ha.1
    have hle_exp : -(b : ℤ) + 1 ≤ -(a : ℤ) := by omega
    rcases Nat.eq_zero_or_pos m_max with rfl | hm_pos
    · have hneg1 : -(b : ℤ) ≠ 0 := by omega
      have hneg2 : -(b : ℤ) + 1 ≠ 0 := by omega
      have hlo := hb.2.2.1
      have hhi := hb.2.2.2
      rw [Nat.cast_zero, zero_zpow _ hneg1] at hlo
      rw [Nat.cast_zero, zero_zpow _ hneg2] at hhi
      linarith
    · have hm1 : (1 : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast hm_pos
      have hpow : (m_max : ℝ) ^ (-(b : ℤ) + 1) ≤ (m_max : ℝ) ^ (-(a : ℤ)) :=
        zpow_le_zpow_right₀ hm1 hle_exp
      linarith [ha.2.2.1, hb.2.2.2]
  rcases lt_trichotomy κ₁ κ₂ with hlt | rfl | hgt
  · exact absurd hlt (fun h ↦ haux h₁ h₂ h)
  · rfl
  · exact absurd hgt (fun h ↦ haux h₂ h₁ h)

/-- Every even edge belongs to a unique scale $\kappa \ge 1$ whenever $m_{\max} \ge 2$. -/
theorem existsUnique_scale_of_isEvenEdge {ι_K : Type*} {K : ι_K → ℕ}
    {m_max : ℕ} (hm : 2 ≤ m_max) {ℓ : PMF (Hypergrid K)} {x y : Hypergrid K}
    (he : isEvenEdge m_max ℓ x y) :
    ∃! κ : ℕ, isScaleEdge m_max ℓ κ x y := by
  classical
  have hw_pos : 0 < edgeWeight ℓ x y := edgeWeight_pos_of_ne ℓ he.2.1
  have hw_lt_one : edgeWeight ℓ x y < 1 :=
    he.2.2.trans ((div_lt_one (by positivity)).mpr (by linarith))
  have hm_real : (2 : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m_max : ℝ) := by linarith
  have hex : ∃ k : ℕ, (edgeWeight ℓ x y)⁻¹ < (m_max : ℝ) ^ k := by
    refine ⟨⌈(edgeWeight ℓ x y)⁻¹⌉₊ + 1, ?_⟩
    have h2pow : ∀ n : ℕ, (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
      intro n
      induction n with
      | zero => norm_num
      | succ n ih =>
        push_cast
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        linarith [show (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n from pow_succ' 2 n]
    have hlt1 : (edgeWeight ℓ x y)⁻¹ < ((⌈(edgeWeight ℓ x y)⁻¹⌉₊ + 1 : ℕ) : ℝ) + 1 := by
      have := Nat.le_ceil (edgeWeight ℓ x y)⁻¹
      push_cast; linarith
    exact hlt1.trans_le ((h2pow _).trans (pow_le_pow_left₀ (by norm_num) hm_real _))
  let κ := Nat.find hex
  have hκ_spec : (edgeWeight ℓ x y)⁻¹ < (m_max : ℝ) ^ κ := Nat.find_spec hex
  have hκ_pos : 1 ≤ κ := by
    by_contra h0
    have hκ0 : κ = 0 := by omega
    rw [hκ0, pow_zero] at hκ_spec
    have hge1 : 1 ≤ (edgeWeight ℓ x y)⁻¹ := (one_le_inv₀ hw_pos).mpr hw_lt_one.le
    linarith
  have hlow : (m_max : ℝ) ^ (-(κ : ℤ)) < edgeWeight ℓ x y := by
    rw [zpow_neg, zpow_natCast]
    exact (inv_lt_comm₀ (pow_pos hm_pos κ) hw_pos).mpr hκ_spec
  have hprev : ¬ ((edgeWeight ℓ x y)⁻¹ < (m_max : ℝ) ^ (κ - 1)) :=
    Nat.find_min hex (by omega)
  push Not at hprev
  have hhigh : edgeWeight ℓ x y ≤ (m_max : ℝ) ^ (-(κ : ℤ) + 1) := by
    have hexp : -(κ : ℤ) + 1 = -((κ - 1 : ℕ) : ℤ) := by omega
    rw [hexp, zpow_neg, zpow_natCast]
    exact (le_inv_comm₀ hw_pos (pow_pos hm_pos _)).mpr hprev
  exact ⟨κ, ⟨hκ_pos, he, hlow, hhigh⟩,
    fun κ' hκ' ↦ scale_eq_of_isScaleEdge hκ' ⟨hκ_pos, he, hlow, hhigh⟩⟩

end EdgeWeightsAndPredicates

/-! ### 3. Greedy max-degree peeling bijection -/

section GreedyPeelOrder

private noncomputable def peelPick {V : Type*} (H : SimpleGraph V)
    (R : Finset V) (hR : R.Nonempty) : V := by
  classical exact (Finset.exists_max_image R (fun u ↦ #(R.filter (H.Adj u))) hR).choose

private lemma peelPick_mem {V : Type*} (H : SimpleGraph V)
    (R : Finset V) (hR : R.Nonempty) : peelPick H R hR ∈ R := by
  classical exact (Finset.exists_max_image R (fun u ↦ #(R.filter (H.Adj u))) hR).choose_spec.1

private lemma peelPick_max_classical {V : Type*} (H : SimpleGraph V)
    (R : Finset V) (hR : R.Nonempty) {v : V} (hv : v ∈ R) :
    #(@Finset.filter V (H.Adj v) (Classical.decRel H.Adj v) R) ≤
      #(@Finset.filter V (H.Adj (peelPick H R hR))
        (Classical.decRel H.Adj (peelPick H R hR)) R) := by
  classical
  exact (Finset.exists_max_image R (fun u ↦ #(R.filter (H.Adj u))) hR).choose_spec.2 v hv

private lemma peelPick_max {V : Type*} (H : SimpleGraph V) [inst : DecidableRel H.Adj]
    (R : Finset V) (hR : R.Nonempty) {v : V} (hv : v ∈ R) :
    #(R.filter (H.Adj v)) ≤ #(R.filter (H.Adj (peelPick H R hR))) := by
  have hmax := peelPick_max_classical H R hR hv
  have hL : @Finset.filter V (H.Adj v) (inst v) R =
      @Finset.filter V (H.Adj v) (Classical.decRel H.Adj v) R := by congr 1
  have hR' : @Finset.filter V (H.Adj (peelPick H R hR)) (inst (peelPick H R hR)) R =
      @Finset.filter V (H.Adj (peelPick H R hR)) (Classical.decRel H.Adj (peelPick H R hR)) R := by
    congr 1
  change #(@Finset.filter V (H.Adj v) (inst v) R) ≤
    #(@Finset.filter V (H.Adj (peelPick H R hR)) (inst (peelPick H R hR)) R)
  rw [hL, hR']
  exact hmax

private noncomputable def peelRem {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) :
    ℕ → Finset V
  | 0 => univ
  | k + 1 =>
    if h : (peelRem H k).Nonempty then
      (peelRem H k).erase (peelPick H (peelRem H k) h)
    else ∅

private lemma card_peelRem {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (k : ℕ) :
    (peelRem H k).card = Fintype.card V - k := by
  induction k with
  | zero => simp [peelRem]
  | succ k ih =>
    simp only [peelRem]
    split_ifs with h
    · rw [Finset.card_erase_of_mem (peelPick_mem H _ h), ih]; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at h
      have h0 : (peelRem H k).card = 0 := by rw [h]; simp
      rw [Finset.card_empty]; omega

private lemma peelRem_anti {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) {a b : ℕ}
    (hab : a ≤ b) : peelRem H b ⊆ peelRem H a := by
  induction hab with
  | refl => exact Subset.rfl
  | @step m _ ih =>
    refine Subset.trans ?_ ih
    simp only [peelRem]
    split_ifs with h
    · exact Finset.erase_subset _ _
    · exact Finset.empty_subset _

private lemma peelRem_nonempty {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (i : Fin (Fintype.card V)) : (peelRem H i.1).Nonempty := by
  rw [← Finset.card_pos, card_peelRem]; omega

private noncomputable def peelVertex {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (i : Fin (Fintype.card V)) : V :=
  peelPick H (peelRem H i.1) (peelRem_nonempty H i)

private lemma peelVertex_bijective {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) :
    Function.Bijective (peelVertex H) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun i j hij ↦ ?_, Fintype.card_fin _⟩
  have hnot (k : Fin (Fintype.card V)) : peelVertex H k ∉ peelRem H (k.1 + 1) := by
    simp only [peelRem, peelRem_nonempty H k, ↓reduceDIte, peelVertex]
    exact Finset.notMem_erase _ _
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hmem : peelVertex H j ∈ peelRem H (i.1 + 1) :=
      peelRem_anti H (Nat.succ_le_of_lt hlt) (peelPick_mem H _ _)
    exact absurd (hij ▸ hmem) (hnot i)
  · rfl
  · have hmem : peelVertex H i ∈ peelRem H (j.1 + 1) :=
      peelRem_anti H (Nat.succ_le_of_lt hgt) (peelPick_mem H _ _)
    exact absurd (hij.symm ▸ hmem) (hnot j)

/-- Greedy max-degree vertex peeling bijection `V ≃ Fin (Fintype.card V)` deleting at each step
a remaining vertex of maximum induced degree in `H`. -/
noncomputable def greedyPeelOrder {V : Type*} [Fintype V] (H : SimpleGraph V) :
    V ≃ Fin (Fintype.card V) := by
  classical exact (Equiv.ofBijective (peelVertex H) (peelVertex_bijective H)).symm

/-- Defining degree-maximality property of `greedyPeelOrder`: whenever `greedyPeelOrder H u ≤
greedyPeelOrder H v`, the degree of `v` in the subgraph induced by `{w | greedyPeelOrder H u ≤
greedyPeelOrder H w}` is at most the degree of `u` in that same induced subgraph. -/
theorem greedyPeelOrder_deg_le {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {u v : V} (huv : greedyPeelOrder H u ≤ greedyPeelOrder H v) :
    #(univ.filter (fun w ↦ greedyPeelOrder H u ≤ greedyPeelOrder H w ∧ H.Adj v w)) ≤
      #(univ.filter (fun w ↦ greedyPeelOrder H u ≤ greedyPeelOrder H w ∧ H.Adj u w)) := by
  classical
  let e := Equiv.ofBijective (peelVertex H) (peelVertex_bijective H)
  let ρ : V ≃ Fin (Fintype.card V) := e.symm
  have hmem_iff (i : Fin (Fintype.card V)) (w : V) :
      w ∈ peelRem H i.1 ↔ i ≤ ρ w := by
    have hw : peelVertex H (ρ w) = w := e.apply_symm_apply w
    rw [← hw]
    constructor
    · intro hmem
      by_contra hlt
      push Not at hlt
      have heq : ρ (peelVertex H (ρ w)) = ρ w := congrArg ρ hw
      rw [heq] at hlt
      have hsub := peelRem_anti H (Nat.succ_le_of_lt hlt)
      have hnot : peelVertex H (ρ w) ∉ peelRem H ((ρ w).1 + 1) := by
        simp only [peelRem, peelRem_nonempty H (ρ w), ↓reduceDIte, peelVertex]
        exact Finset.notMem_erase _ _
      exact hnot (hsub hmem)
    · intro hle
      have heq : ρ (peelVertex H (ρ w)) = ρ w := congrArg ρ hw
      rw [heq] at hle
      exact peelRem_anti H hle (peelPick_mem H _ _)
  let i := ρ u
  have hu : peelPick H (peelRem H i.1) (peelRem_nonempty H i) = u := e.apply_symm_apply u
  have hv_mem : v ∈ peelRem H i.1 := (hmem_iff i v).mpr huv
  have hmax := peelPick_max H (peelRem H i.1) (peelRem_nonempty H i) hv_mem
  rw [hu] at hmax
  have hfilter (x : V) :
      (peelRem H i.1).filter (H.Adj x) =
        univ.filter (fun w ↦ greedyPeelOrder H u ≤ greedyPeelOrder H w ∧ H.Adj x w) := by
    ext w
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [mem_univ, true_and, and_congr_left_iff]
    intro _
    exact hmem_iff i w
  calc #(univ.filter (fun w ↦ greedyPeelOrder H u ≤ greedyPeelOrder H w ∧ H.Adj v w))
      = #((peelRem H i.1).filter (H.Adj v)) := by congr 1; exact (hfilter v).symm
    _ ≤ #((peelRem H i.1).filter (H.Adj u)) := hmax
    _ = #(univ.filter (fun w ↦ greedyPeelOrder H u ≤ greedyPeelOrder H w ∧ H.Adj u w)) := by
        congr 1; exact hfilter u

end GreedyPeelOrder

/-! ### 4. Directed hypergrid orientations $G^{[u]}, G^{[z]}, \mathcal{H}^{[\kappa]}, G^{[\kappa]},
G^{[r]}, G', G$ -/

section HypergridOrientations

/-- Directed graph $G^{[u]}$ orienting uneven edges from higher probability to lower probability
($\ell(x) > \ell(y)$). -/
noncomputable def unevenDigraph {ι_K : Type*} {K : ι_K → ℕ}
    (m_max : ℕ) (ℓ : PMF (Hypergrid K)) : Digraph (Hypergrid K) where
  Adj x y := isUnevenEdge m_max ℓ x y ∧ ℓ.toProbDist y < ℓ.toProbDist x

@[simp, grind =]
lemma unevenDigraph_adj_iff {ι_K : Type*} {K : ι_K → ℕ}
    {m_max : ℕ} {ℓ : PMF (Hypergrid K)} {x y : Hypergrid K} :
    (unevenDigraph m_max ℓ).Adj x y ↔
      isUnevenEdge m_max ℓ x y ∧ ℓ.toProbDist y < ℓ.toProbDist x := by rfl

/-- Directed graph $G^{[z]}$ orienting zero edges ($\ell(x) = \ell(y)$) via `Fintype.equivFin`. -/
noncomputable def zeroDigraph {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] (ℓ : PMF (Hypergrid K)) : Digraph (Hypergrid K) where
  Adj x y := isZeroEdge ℓ x y ∧ Fintype.equivFin (Hypergrid K) x < Fintype.equivFin (Hypergrid K) y

@[simp, grind =]
lemma zeroDigraph_adj_iff {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] {ℓ : PMF (Hypergrid K)} {x y : Hypergrid K} :
    (zeroDigraph ℓ).Adj x y ↔
      isZeroEdge ℓ x y ∧ Fintype.equivFin (Hypergrid K) x < Fintype.equivFin (Hypergrid K) y := by
  rfl

/-- Predicate that vertex `x` has at least one outgoing arc in `unevenDigraph m_max ℓ` along
coordinate direction `i`. -/
def hasUnevenOutAlong {ι_K : Type*} [DecidableEq ι_K] {K : ι_K → ℕ}
    (m_max : ℕ) (ℓ : PMF (Hypergrid K)) (x : Hypergrid K) (i : ι_K) : Prop :=
  ∃ c : ZMod (K i), (unevenDigraph m_max ℓ).Adj x (coordUpdate x i c)

lemma hasUnevenOutAlong_iff {ι_K : Type*} [DecidableEq ι_K] {K : ι_K → ℕ}
    {m_max : ℕ} {ℓ : PMF (Hypergrid K)} {x : Hypergrid K} {i : ι_K} :
    hasUnevenOutAlong m_max ℓ x i ↔
      ∃ c : ZMod (K i), (unevenDigraph m_max ℓ).Adj x (coordUpdate x i c) := by rfl

/-- Undirected subgraph $\mathcal{H}^{[\kappa]}$ of scale-$\kappa$ even edges $\{x, x^{(i) \to b}\}$
whose endpoints `x` and `x^{(i) → b}` have no outgoing uneven arcs along coordinate `i`. -/
def scaleCleanGraph {ι_K : Type*} [DecidableEq ι_K] {K : ι_K → ℕ}
    (m_max : ℕ) (ℓ : PMF (Hypergrid K)) (κ : ℕ) : SimpleGraph (Hypergrid K) where
  Adj x y := ∃ i : ι_K, ∃ b : ZMod (K i),
    x i ≠ b ∧ y = coordUpdate x i b ∧ isScaleEdge m_max ℓ κ x y ∧
      ¬ hasUnevenOutAlong m_max ℓ x i ∧ ¬ hasUnevenOutAlong m_max ℓ y i
  symm := ⟨by
    rintro x y ⟨i, b, hne, rfl, hscale, hnx, hny⟩
    refine ⟨i, x i, ?_, ?_, isScaleEdge_symm hscale, hny, hnx⟩
    · rw [coordUpdate_same]; exact hne.symm
    · ext j
      by_cases hji : j = i
      · subst hji; simp
      · simp [coordUpdate_of_ne, hji]⟩
  loopless := ⟨by
    rintro x ⟨i, b, hne, heq, _⟩
    have h1 := congrFun heq i
    rw [coordUpdate_same] at h1
    exact hne h1⟩

lemma scaleCleanGraph_adj_iff {ι_K : Type*} [DecidableEq ι_K] {K : ι_K → ℕ}
    {m_max : ℕ} {ℓ : PMF (Hypergrid K)} {κ : ℕ} {x y : Hypergrid K} :
    (scaleCleanGraph m_max ℓ κ).Adj x y ↔
      ∃ i : ι_K, ∃ b : ZMod (K i),
        x i ≠ b ∧ y = coordUpdate x i b ∧ isScaleEdge m_max ℓ κ x y ∧
          ¬ hasUnevenOutAlong m_max ℓ x i ∧ ¬ hasUnevenOutAlong m_max ℓ y i := by rfl

@[simp]
lemma scaleCleanGraph_adj_coordUpdate_iff {ι_K : Type*} [DecidableEq ι_K] {K : ι_K → ℕ}
    (m_max : ℕ) (ℓ : PMF (Hypergrid K)) (κ : ℕ)
    (x : Hypergrid K) (i : ι_K) (b : ZMod (K i)) :
    (scaleCleanGraph m_max ℓ κ).Adj x (coordUpdate x i b) ↔
      x i ≠ b ∧ isScaleEdge m_max ℓ κ x (coordUpdate x i b) ∧
        ¬ hasUnevenOutAlong m_max ℓ x i ∧
        ¬ hasUnevenOutAlong m_max ℓ (coordUpdate x i b) i := by
  rw [scaleCleanGraph_adj_iff]
  constructor
  · rintro ⟨j, c, hxj, heq, hscale, hnx, hny⟩
    have hxib : x i ≠ b := by
      intro h
      rw [← h, coordUpdate_eq_self] at heq
      have h1 := congrFun heq j
      rw [coordUpdate_same] at h1
      exact hxj h1
    have hij : i = j := coordUpdate_unique_coord hxib heq
    subst hij
    exact ⟨hxib, hscale, hnx, hny⟩
  · rintro ⟨hxib, hscale, hnx, hny⟩
    exact ⟨i, b, hxib, rfl, hscale, hnx, hny⟩

/-- Directed graph $G^{[\kappa]}$ orienting `scaleCleanGraph m_max ℓ κ` along `greedyPeelOrder`
for $\kappa \ge 1$ (and equal to $\bot$ at $\kappa = 0$). -/
noncomputable def scaleDigraph {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] (m_max : ℕ) (ℓ : PMF (Hypergrid K)) (κ : ℕ) :
    Digraph (Hypergrid K) :=
  if κ = 0 then ⊥
  else
    { Adj x y := (scaleCleanGraph m_max ℓ κ).Adj x y ∧
        greedyPeelOrder (scaleCleanGraph m_max ℓ κ) x <
          greedyPeelOrder (scaleCleanGraph m_max ℓ κ) y }

@[simp]
lemma scaleDigraph_zero {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] (m_max : ℕ) (ℓ : PMF (Hypergrid K)) :
    scaleDigraph m_max ℓ 0 = ⊥ := by
  simp [scaleDigraph]

lemma scaleDigraph_adj_iff {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] {m_max : ℕ} {ℓ : PMF (Hypergrid K)} {κ : ℕ} {x y : Hypergrid K} :
    (scaleDigraph m_max ℓ κ).Adj x y ↔
      1 ≤ κ ∧ (scaleCleanGraph m_max ℓ κ).Adj x y ∧
        greedyPeelOrder (scaleCleanGraph m_max ℓ κ) x <
          greedyPeelOrder (scaleCleanGraph m_max ℓ κ) y := by
  dsimp only [scaleDigraph]
  split_ifs with h0
  · subst h0; simp
  · simp [Nat.one_le_iff_ne_zero.mpr h0]

/-- Finite support of `scaleDigraph`: for all sufficiently large scales $\kappa$,
`scaleDigraph m_max ℓ κ = ⊥`. -/
theorem exists_scaleDigraph_eq_bot_of_gt {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K]
    {K : ι_K → ℕ} [∀ i, NeZero (K i)] (m_max : ℕ) (ℓ : PMF (Hypergrid K)) :
    ∃ K_max : ℕ, ∀ κ : ℕ, K_max < κ → scaleDigraph m_max ℓ κ = ⊥ := by
  classical
  by_cases hm : 2 ≤ m_max
  · let scaleOf (p : Hypergrid K × Hypergrid K) : ℕ :=
      if he : isEvenEdge m_max ℓ p.1 p.2 then (existsUnique_scale_of_isEvenEdge hm he).choose
      else 0
    refine ⟨univ.sup scaleOf, fun κ hκ ↦ ?_⟩
    ext x y
    simp only [Digraph.bot_adj, iff_false, scaleDigraph_adj_iff, scaleCleanGraph_adj_iff]
    rintro ⟨_, ⟨_, _, _, _, hscale, _⟩, _⟩
    have he : isEvenEdge m_max ℓ x y := hscale.2.1
    have huniq := (existsUnique_scale_of_isEvenEdge hm he).choose_spec.2 κ hscale
    have hle : scaleOf (x, y) ≤ univ.sup scaleOf := Finset.le_sup (mem_univ (x, y))
    have hval : scaleOf (x, y) = κ := by
      simp only [scaleOf, dite_eq_left_iff.mpr fun h ↦ absurd he h, ← huniq]
    omega
  · refine ⟨1, fun κ hκ ↦ ?_⟩
    ext x y
    simp only [Digraph.bot_adj, iff_false, scaleDigraph_adj_iff, scaleCleanGraph_adj_iff]
    rintro ⟨_, ⟨_, _, _, _, hscale, _⟩, _⟩
    have hm_cases : m_max = 0 ∨ m_max = 1 := by omega
    rcases hm_cases with rfl | rfl
    · have h1 := hscale.2.2.1
      have h2 := hscale.2.2.2
      rw [Nat.cast_zero, zero_zpow _ (by omega)] at h1
      rw [Nat.cast_zero, zero_zpow _ (by omega)] at h2
      linarith
    · have h1 := hscale.2.2.1
      have h2 := hscale.2.2.2
      simp only [Nat.cast_one, one_zpow] at h1 h2
      linarith

/-- Directed graph $G^{[r]}$ orienting remaining even edges $\{x, x^{(i) \to b}\}$ (those where at
least one endpoint has an outgoing uneven arc along direction `i`) from endpoints possessing an
outgoing uneven arc along `i`. -/
noncomputable def remDigraph {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] (m_max : ℕ) (ℓ : PMF (Hypergrid K)) :
    Digraph (Hypergrid K) where
  Adj x y :=
    ∃ i : ι_K, ∃ b : ZMod (K i),
      x i ≠ b ∧ y = coordUpdate x i b ∧ isEvenEdge m_max ℓ x y ∧
        hasUnevenOutAlong m_max ℓ x i ∧
        (¬ hasUnevenOutAlong m_max ℓ y i ∨
          Fintype.equivFin (Hypergrid K) x < Fintype.equivFin (Hypergrid K) y)

lemma remDigraph_adj_iff {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] {m_max : ℕ} {ℓ : PMF (Hypergrid K)} {x y : Hypergrid K} :
    (remDigraph m_max ℓ).Adj x y ↔
      ∃ i : ι_K, ∃ b : ZMod (K i),
        x i ≠ b ∧ y = coordUpdate x i b ∧ isEvenEdge m_max ℓ x y ∧
          hasUnevenOutAlong m_max ℓ x i ∧
          (¬ hasUnevenOutAlong m_max ℓ y i ∨
            Fintype.equivFin (Hypergrid K) x < Fintype.equivFin (Hypergrid K) y) := by rfl

@[simp]
lemma remDigraph_adj_coordUpdate_iff {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] (m_max : ℕ) (ℓ : PMF (Hypergrid K))
    (x : Hypergrid K) (i : ι_K) (b : ZMod (K i)) :
    (remDigraph m_max ℓ).Adj x (coordUpdate x i b) ↔
      x i ≠ b ∧ isEvenEdge m_max ℓ x (coordUpdate x i b) ∧
        hasUnevenOutAlong m_max ℓ x i ∧
        (¬ hasUnevenOutAlong m_max ℓ (coordUpdate x i b) i ∨
          Fintype.equivFin (Hypergrid K) x <
            Fintype.equivFin (Hypergrid K) (coordUpdate x i b)) := by
  rw [remDigraph_adj_iff]
  constructor
  · rintro ⟨j, c, hxj, heq, heven, hxout, htie⟩
    have hxib : x i ≠ b := by
      intro h
      rw [← h, coordUpdate_eq_self] at heq
      have h1 := congrFun heq j
      rw [coordUpdate_same] at h1
      exact hxj h1
    have hij : i = j := coordUpdate_unique_coord hxib heq
    subst hij
    exact ⟨hxib, heven, hxout, htie⟩
  · rintro ⟨hxib, heven, hxout, htie⟩
    exact ⟨i, b, hxib, rfl, heven, hxout, htie⟩

/-- Every arc $(x, x^{(i) \to b})$ of `remDigraph m_max ℓ` originates at a vertex `x` that has an
outgoing uneven arc along the same direction `i`. -/
lemma hasUnevenOutAlong_of_remDigraph_adj {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K]
    {K : ι_K → ℕ} [∀ i, NeZero (K i)] {m_max : ℕ} {ℓ : PMF (Hypergrid K)}
    {x : Hypergrid K} {i : ι_K} {b : ZMod (K i)}
    (hadj : (remDigraph m_max ℓ).Adj x (coordUpdate x i b)) :
    hasUnevenOutAlong m_max ℓ x i :=
  ((remDigraph_adj_coordUpdate_iff m_max ℓ x i b).mp hadj).2.2.1

/-- Nonzero-edge directed graph $G' = G^{[u]} \sqcup G^{[r]} \sqcup \bigsqcup_{\kappa \ge 1}
G^{[\kappa]}$. -/
noncomputable def nonZeroDigraph {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] (m_max : ℕ) (ℓ : PMF (Hypergrid K)) : Digraph (Hypergrid K) :=
  unevenDigraph m_max ℓ ⊔ remDigraph m_max ℓ ⊔ ⨆ κ : ℕ, scaleDigraph m_max ℓ κ

lemma nonZeroDigraph_def {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] (m_max : ℕ) (ℓ : PMF (Hypergrid K)) :
    nonZeroDigraph m_max ℓ =
      unevenDigraph m_max ℓ ⊔ remDigraph m_max ℓ ⊔ ⨆ κ : ℕ, scaleDigraph m_max ℓ κ := by rfl

lemma nonZeroDigraph_adj_iff {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] {m_max : ℕ} {ℓ : PMF (Hypergrid K)} {x y : Hypergrid K} :
    (nonZeroDigraph m_max ℓ).Adj x y ↔
      ((unevenDigraph m_max ℓ).Adj x y ∨ (remDigraph m_max ℓ).Adj x y) ∨
        ∃ κ : ℕ, (scaleDigraph m_max ℓ κ).Adj x y := by
  simp [nonZeroDigraph_def]

/-- Full hypergrid orientation $G = G^{[z]} \sqcup G'$. -/
noncomputable def fullOrientation {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] (m_max : ℕ) (ℓ : PMF (Hypergrid K)) : Digraph (Hypergrid K) :=
  zeroDigraph ℓ ⊔ nonZeroDigraph m_max ℓ

lemma fullOrientation_def {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] (m_max : ℕ) (ℓ : PMF (Hypergrid K)) :
    fullOrientation m_max ℓ = zeroDigraph ℓ ⊔ nonZeroDigraph m_max ℓ := by rfl

lemma fullOrientation_adj_iff {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] {m_max : ℕ} {ℓ : PMF (Hypergrid K)} {x y : Hypergrid K} :
    (fullOrientation m_max ℓ).Adj x y ↔
      (zeroDigraph ℓ).Adj x y ∨ (nonZeroDigraph m_max ℓ).Adj x y := by
  simp [fullOrientation_def]

/-- Every outgoing arc in `nonZeroDigraph m_max ℓ` starts at a vertex of strictly positive
probability mass. -/
theorem pos_of_nonZeroDigraph_adj {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] {m_max : ℕ} {ℓ : PMF (Hypergrid K)} {x y : Hypergrid K}
    (hadj : (nonZeroDigraph m_max ℓ).Adj x y) : 0 < ℓ.toProbDist x := by
  rw [nonZeroDigraph_adj_iff] at hadj
  rcases hadj with (hu | hr) | ⟨κ, hκ⟩
  · exact lt_of_le_of_lt (ℓ.toProbDist_nonneg y) hu.2
  · rw [remDigraph_adj_iff] at hr
    rcases hr with ⟨_, _, _, _, he, _⟩
    exact (pos_of_isEvenEdge he).1
  · rw [scaleDigraph_adj_iff, scaleCleanGraph_adj_iff] at hκ
    rcases hκ with ⟨_, ⟨_, _, _, _, hsc, _⟩, _⟩
    exact (pos_of_isEvenEdge hsc.2.1).1

private lemma disjoint_of_adj_false {V : Type*} {D₁ D₂ : Digraph V}
    (h : ∀ x y, D₁.Adj x y → D₂.Adj x y → False) : Disjoint D₁ D₂ := by
  rw [disjoint_iff]
  ext x y
  simp only [Digraph.inf_adj, Digraph.bot_adj, iff_false]
  exact fun ⟨h₁, h₂⟩ ↦ h x y h₁ h₂

lemma disjoint_zeroDigraph_unevenDigraph {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K]
    {K : ι_K → ℕ} [∀ i, NeZero (K i)] (m_max : ℕ) (ℓ : PMF (Hypergrid K)) :
    Disjoint (zeroDigraph ℓ) (unevenDigraph m_max ℓ) :=
  disjoint_of_adj_false fun _ _ hz hu ↦ hu.1.2.1 hz.1.2

lemma disjoint_zeroDigraph_remDigraph {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] (m_max : ℕ) (ℓ : PMF (Hypergrid K)) :
    Disjoint (zeroDigraph ℓ) (remDigraph m_max ℓ) :=
  disjoint_of_adj_false fun _ _ hz ⟨_, _, _, _, he, _⟩ ↦ he.2.1 hz.1.2

lemma disjoint_zeroDigraph_scaleDigraph {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K]
    {K : ι_K → ℕ} [∀ i, NeZero (K i)] (m_max : ℕ) (ℓ : PMF (Hypergrid K)) (κ : ℕ) :
    Disjoint (zeroDigraph ℓ) (scaleDigraph m_max ℓ κ) :=
  disjoint_of_adj_false fun _ _ hz hs ↦ by
    rw [scaleDigraph_adj_iff, scaleCleanGraph_adj_iff] at hs
    rcases hs with ⟨_, ⟨_, _, _, _, hsc, _⟩, _⟩
    exact hsc.2.1.2.1 hz.1.2

lemma disjoint_unevenDigraph_remDigraph {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K]
    {K : ι_K → ℕ} [∀ i, NeZero (K i)] (m_max : ℕ) (ℓ : PMF (Hypergrid K)) :
    Disjoint (unevenDigraph m_max ℓ) (remDigraph m_max ℓ) :=
  disjoint_of_adj_false fun _ _ hu ⟨_, _, _, _, he, _⟩ ↦ not_lt_of_ge hu.1.2.2 he.2.2

lemma disjoint_unevenDigraph_scaleDigraph {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K]
    {K : ι_K → ℕ} [∀ i, NeZero (K i)] (m_max : ℕ) (ℓ : PMF (Hypergrid K)) (κ : ℕ) :
    Disjoint (unevenDigraph m_max ℓ) (scaleDigraph m_max ℓ κ) :=
  disjoint_of_adj_false fun _ _ hu hs ↦ by
    rw [scaleDigraph_adj_iff, scaleCleanGraph_adj_iff] at hs
    rcases hs with ⟨_, ⟨_, _, _, _, hsc, _⟩, _⟩
    exact not_lt_of_ge hu.1.2.2 hsc.2.1.2.2

lemma disjoint_remDigraph_scaleDigraph {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K]
    {K : ι_K → ℕ} [∀ i, NeZero (K i)] (m_max : ℕ) (ℓ : PMF (Hypergrid K)) (κ : ℕ) :
    Disjoint (remDigraph m_max ℓ) (scaleDigraph m_max ℓ κ) :=
  disjoint_of_adj_false fun x _ hr hs ↦ by
    rcases hr with ⟨i, b, _, rfl, _, hxout, _⟩
    rw [scaleDigraph_adj_iff, scaleCleanGraph_adj_coordUpdate_iff] at hs
    exact hs.2.1.2.2.1 hxout

lemma disjoint_scaleDigraph_of_ne {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K]
    {K : ι_K → ℕ} [∀ i, NeZero (K i)] (m_max : ℕ) (ℓ : PMF (Hypergrid K))
    {κ₁ κ₂ : ℕ} (hne : κ₁ ≠ κ₂) :
    Disjoint (scaleDigraph m_max ℓ κ₁) (scaleDigraph m_max ℓ κ₂) :=
  disjoint_of_adj_false fun _ _ h₁ h₂ ↦ by
    rw [scaleDigraph_adj_iff, scaleCleanGraph_adj_iff] at h₁ h₂
    rcases h₁ with ⟨_, ⟨_, _, _, _, hs₁, _⟩, _⟩
    rcases h₂ with ⟨_, ⟨_, _, _, _, hs₂, _⟩, _⟩
    exact hne (scale_eq_of_isScaleEdge hs₁ hs₂)

lemma disjoint_zeroDigraph_nonZeroDigraph {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K]
    {K : ι_K → ℕ} [∀ i, NeZero (K i)] (m_max : ℕ) (ℓ : PMF (Hypergrid K)) :
    Disjoint (zeroDigraph ℓ) (nonZeroDigraph m_max ℓ) :=
  disjoint_of_adj_false fun x y hz hnz ↦ by
    rw [nonZeroDigraph_adj_iff] at hnz
    rcases hnz with (hu | hr) | ⟨κ, hκ⟩
    · exact (disjoint_zeroDigraph_unevenDigraph m_max ℓ).le_bot ⟨hz, hu⟩
    · exact (disjoint_zeroDigraph_remDigraph m_max ℓ).le_bot ⟨hz, hr⟩
    · exact (disjoint_zeroDigraph_scaleDigraph m_max ℓ κ).le_bot ⟨hz, hκ⟩

private lemma fullOrientation_adj_imp_hypergridGraph {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K]
    {K : ι_K → ℕ} [∀ i, NeZero (K i)] {m_max : ℕ} {ℓ : PMF (Hypergrid K)} {x y : Hypergrid K}
    (hadj : (fullOrientation m_max ℓ).Adj x y) : (hypergridGraph K).Adj x y := by
  rw [fullOrientation_adj_iff, nonZeroDigraph_adj_iff] at hadj
  rcases hadj with hz | ((hu | hr) | ⟨_, hκ⟩)
  · exact hz.1.1
  · exact hu.1.1
  · rcases hr with ⟨_, _, _, _, he, _⟩; exact he.1
  · rw [scaleDigraph_adj_iff, scaleCleanGraph_adj_iff] at hκ
    rcases hκ with ⟨_, ⟨_, _, _, _, hs, _⟩, _⟩; exact hs.2.1.1

/-- For `2 ≤ m_max`, `fullOrientation m_max ℓ` is an orientation of `hypergridGraph K`. -/
theorem isOrientationOf_fullOrientation {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K]
    {K : ι_K → ℕ} [∀ i, NeZero (K i)] {m_max : ℕ} (hm : 2 ≤ m_max) (ℓ : PMF (Hypergrid K)) :
    (fullOrientation m_max ℓ).IsOrientationOf (hypergridGraph K) := by
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  constructor
  · ext x y
    simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false]
    rintro ⟨hxy, hyx⟩
    obtain ⟨i, b, hxib, rfl⟩ :=
      hypergridGraph_adj_iff_exists_coordUpdate.mp (fullOrientation_adj_imp_hypergridGraph hxy)
    let y := coordUpdate x i b
    have hyix : y i ≠ x i := by simp [y, hxib.symm]
    have hx_eq : x = coordUpdate y i (x i) := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [y]
      · simp [y, coordUpdate_of_ne, hji]
    rw [fullOrientation_adj_iff, nonZeroDigraph_adj_iff] at hxy hyx
    rcases hxy with hz1 | ((hu1 | hr1) | ⟨κ₁, hs1⟩)
    · rcases hyx with hz2 | ((hu2 | hr2) | ⟨κ₂, hs2⟩)
      · exact lt_asymm hz1.2 hz2.2
      · exact hu2.1.2.1 hz1.1.2.symm
      · rcases hr2 with ⟨_, _, _, _, he2, _⟩; exact he2.2.1 hz1.1.2.symm
      · rw [scaleDigraph_adj_iff, scaleCleanGraph_adj_iff] at hs2
        rcases hs2 with ⟨_, ⟨_, _, _, _, hsc2, _⟩, _⟩; exact hsc2.2.1.2.1 hz1.1.2.symm
    · rcases hyx with hz2 | ((hu2 | hr2) | ⟨κ₂, hs2⟩)
      · exact hu1.1.2.1 hz2.1.2.symm
      · exact lt_asymm hu1.2 hu2.2
      · rcases hr2 with ⟨_, _, _, _, he2, _⟩
        exact not_lt_of_ge (isUnevenEdge_symm hu1.1).2.2 he2.2.2
      · rw [scaleDigraph_adj_iff, scaleCleanGraph_adj_iff] at hs2
        rcases hs2 with ⟨_, ⟨_, _, _, _, hsc2, _⟩, _⟩
        exact not_lt_of_ge (isUnevenEdge_symm hu1.1).2.2 hsc2.2.1.2.2
    · rw [remDigraph_adj_coordUpdate_iff] at hr1
      rcases hyx with hz2 | ((hu2 | hr2) | ⟨κ₂, hs2⟩)
      · exact hr1.2.1.2.1 hz2.1.2.symm
      · exact not_lt_of_ge hu2.1.2.2 (isEvenEdge_symm hr1.2.1).2.2
      · have hr2' : (remDigraph m_max ℓ).Adj y (coordUpdate y i (x i)) := by rwa [← hx_eq]
        rw [remDigraph_adj_coordUpdate_iff, ← hx_eq] at hr2'
        rcases hr1.2.2.2 with hny | hlt1
        · exact hny hr2'.2.2.1
        · rcases hr2'.2.2.2 with hnx | hlt2
          · exact hnx hr1.2.2.1
          · exact lt_asymm hlt1 hlt2
      · have hs2' : (scaleDigraph m_max ℓ κ₂).Adj y (coordUpdate y i (x i)) := by rwa [← hx_eq]
        rw [scaleDigraph_adj_iff, scaleCleanGraph_adj_coordUpdate_iff, ← hx_eq] at hs2'
        exact hs2'.2.1.2.2.2 hr1.2.2.1
    · rw [scaleDigraph_adj_iff, scaleCleanGraph_adj_coordUpdate_iff] at hs1
      rcases hyx with hz2 | ((hu2 | hr2) | ⟨κ₂, hs2⟩)
      · exact hs1.2.1.2.1.2.1.2.1 hz2.1.2.symm
      · exact not_lt_of_ge hu2.1.2.2 (isEvenEdge_symm hs1.2.1.2.1.2.1).2.2
      · have hr2' : (remDigraph m_max ℓ).Adj y (coordUpdate y i (x i)) := by rwa [← hx_eq]
        rw [remDigraph_adj_coordUpdate_iff, ← hx_eq] at hr2'
        exact hs1.2.1.2.2.2 hr2'.2.2.1
      · rw [scaleDigraph_adj_iff] at hs2
        have hκeq : κ₁ = κ₂ := by
          rw [scaleCleanGraph_adj_iff] at hs2
          rcases hs2.2.1 with ⟨_, _, _, _, hsc2, _⟩
          exact scale_eq_of_isScaleEdge hs1.2.1.2.1 (isScaleEdge_symm hsc2)
        subst hκeq
        exact lt_asymm hs1.2.2 hs2.2.2
  · ext x y
    simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj]
    refine ⟨fun h ↦ h.elim fullOrientation_adj_imp_hypergridGraph
      (fun hyx ↦ (fullOrientation_adj_imp_hypergridGraph hyx).symm), fun hadj ↦ ?_⟩
    have hxy_ne : x ≠ y := hadj.ne
    by_cases hprob_eq : ℓ.toProbDist x = ℓ.toProbDist y
    · rcases lt_trichotomy (Fintype.equivFin (Hypergrid K) x)
        (Fintype.equivFin (Hypergrid K) y) with hlt | heq | hgt
      · exact .inl (fullOrientation_adj_iff.mpr (.inl ⟨⟨hadj, hprob_eq⟩, hlt⟩))
      · exact absurd ((Fintype.equivFin (Hypergrid K)).injective heq) hxy_ne
      · exact .inr (fullOrientation_adj_iff.mpr (.inl ⟨⟨hadj.symm, hprob_eq.symm⟩, hgt⟩))
    · by_cases huneven : (m_max : ℝ) / ((m_max : ℝ) + 1) ≤ edgeWeight ℓ x y
      · rcases lt_or_gt_of_ne hprob_eq with hlt | hgt
        · exact .inr (fullOrientation_adj_iff.mpr (.inr (nonZeroDigraph_adj_iff.mpr
            (.inl (.inl ⟨⟨hadj.symm, Ne.symm hprob_eq, by rwa [edgeWeight_comm]⟩, hlt⟩)))))
        · exact .inl (fullOrientation_adj_iff.mpr (.inr (nonZeroDigraph_adj_iff.mpr
            (.inl (.inl ⟨⟨hadj, hprob_eq, huneven⟩, hgt⟩)))))
      · push Not at huneven
        have heven : isEvenEdge m_max ℓ x y := ⟨hadj, hprob_eq, huneven⟩
        obtain ⟨i, b, hxib, rfl⟩ := hypergridGraph_adj_iff_exists_coordUpdate.mp hadj
        let y := coordUpdate x i b
        have hx_eq : x = coordUpdate y i (x i) := by
          ext j
          by_cases hji : j = i
          · subst hji; simp [y]
          · simp [y, coordUpdate_of_ne, hji]
        have hyix : y i ≠ x i := by simp [y, hxib.symm]
        by_cases hxout : hasUnevenOutAlong m_max ℓ x i
        · by_cases hyout : hasUnevenOutAlong m_max ℓ y i
          · rcases lt_trichotomy (Fintype.equivFin (Hypergrid K) x)
              (Fintype.equivFin (Hypergrid K) y) with hlt | heq | hgt
            · exact .inl (fullOrientation_adj_iff.mpr (.inr (nonZeroDigraph_adj_iff.mpr
                (.inl (.inr ⟨i, b, hxib, rfl, heven, hxout, .inr hlt⟩)))))
            · exact absurd ((Fintype.equivFin (Hypergrid K)).injective heq) hxy_ne
            · exact .inr (fullOrientation_adj_iff.mpr (.inr (nonZeroDigraph_adj_iff.mpr
                (.inl (.inr ⟨i, x i, hyix, hx_eq, isEvenEdge_symm heven, hyout, .inr hgt⟩)))))
          · exact .inl (fullOrientation_adj_iff.mpr (.inr (nonZeroDigraph_adj_iff.mpr
              (.inl (.inr ⟨i, b, hxib, rfl, heven, hxout, .inl hyout⟩)))))
        · by_cases hyout : hasUnevenOutAlong m_max ℓ y i
          · exact .inr (fullOrientation_adj_iff.mpr (.inr (nonZeroDigraph_adj_iff.mpr
              (.inl (.inr ⟨i, x i, hyix, hx_eq, isEvenEdge_symm heven, hyout, .inl hxout⟩)))))
          · obtain ⟨κ, hκ, _⟩ := existsUnique_scale_of_isEvenEdge hm heven
            have hclean : (scaleCleanGraph m_max ℓ κ).Adj x y :=
              ⟨i, b, hxib, rfl, hκ, hxout, hyout⟩
            rcases lt_trichotomy (greedyPeelOrder (scaleCleanGraph m_max ℓ κ) x)
                (greedyPeelOrder (scaleCleanGraph m_max ℓ κ) y) with hlt | heq | hgt
            · exact .inl (fullOrientation_adj_iff.mpr (.inr (nonZeroDigraph_adj_iff.mpr
                (.inr ⟨κ, scaleDigraph_adj_iff.mpr ⟨hκ.1, hclean, hlt⟩⟩))))
            · exact absurd ((greedyPeelOrder _).injective heq) hxy_ne
            · exact .inr (fullOrientation_adj_iff.mpr (.inr (nonZeroDigraph_adj_iff.mpr
                (.inr ⟨κ, scaleDigraph_adj_iff.mpr ⟨hκ.1, hclean.symm, hgt⟩⟩))))

/-- Coordinatewise outdegree decomposition for any subdigraph `D` whose arcs from `x` lie in
`hypergridGraph K`. -/
lemma sum_card_coordUpdate_eq_outDegree {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K]
    {K : ι_K → ℕ} [∀ i, NeZero (K i)] (D : Digraph (Hypergrid K)) [DecidableRel D.Adj]
    (x : Hypergrid K) (hsub : ∀ y, D.Adj x y → (hypergridGraph K).Adj x y) :
    ∑ i : ι_K, #(univ.filter (fun b : ZMod (K i) ↦ D.Adj x (coordUpdate x i b))) =
      D.outDegree x := by
  rw [D.outDegree_eq_card_filter, ← Finset.card_sigma]
  refine Finset.card_bij (fun p _ ↦ coordUpdate x p.1 p.2) ?_ ?_ ?_
  · intro p hp
    simp only [mem_sigma, mem_univ, mem_filter, true_and] at hp ⊢
    exact hp
  · rintro ⟨i₁, b₁⟩ hp₁ ⟨i₂, b₂⟩ hp₂ heq
    simp only [mem_sigma, mem_univ, mem_filter, true_and] at hp₁ hp₂
    have hne₁ : x i₁ ≠ b₁ := (hypergridGraph_adj_coordUpdate_iff x i₁ b₁).mp (hsub _ hp₁)
    have hij : i₁ = i₂ := coordUpdate_unique_coord hne₁ heq
    subst hij
    have hb : b₁ = b₂ := by
      have h1 := congrFun heq i₁
      simpa using h1
    subst hb; rfl
  · intro y hy
    rw [mem_filter] at hy
    obtain ⟨i, b, _, rfl⟩ := hypergridGraph_adj_iff_exists_coordUpdate.mp (hsub y hy.2)
    exact ⟨⟨i, b⟩, by simp [hy.2], rfl⟩

end HypergridOrientations

/-! ### 5. Bounded incoming arcs, squared relative difference bound, and ratio bound -/

section DegreeAndRatioBounds

/-- If every vertex in `U` has outdegree at most `g` in `scaleDigraph m_max ℓ κ`, then any vertex
`v ∉ U` receives at most `g` incoming arcs from `U` in `scaleDigraph m_max ℓ κ`. -/
theorem lemma3_4 {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] (m_max : ℕ) (ℓ : PMF (Hypergrid K)) (κ : ℕ)
    [DecidableRel (scaleDigraph m_max ℓ κ).Adj]
    (U : Finset (Hypergrid K)) {v : Hypergrid K} (_hv : v ∉ U) {g : ℕ}
    (hdeg : ∀ u ∈ U, (scaleDigraph m_max ℓ κ).outDegree u ≤ g) :
    #(U.filter (fun u ↦ (scaleDigraph m_max ℓ κ).Adj u v)) ≤ g := by
  classical
  by_cases hκ0 : κ = 0
  · subst hκ0
    have hempty : U.filter (fun u ↦ (scaleDigraph m_max ℓ 0).Adj u v) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro u _; simp
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le g
  · have hκ1 : 1 ≤ κ := Nat.one_le_iff_ne_zero.mpr hκ0
    let H := scaleCleanGraph m_max ℓ κ
    let ρ := greedyPeelOrder H
    obtain ⟨s, hs_mem, hs_min⟩ :=
      Finset.exists_min_image (insert v U) ρ (Finset.insert_nonempty v U)
    rcases Finset.mem_insert.mp hs_mem with hsv | hsU
    · have hempty : U.filter (fun u ↦ (scaleDigraph m_max ℓ κ).Adj u v) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro u hu hadj
        rw [scaleDigraph_adj_iff] at hadj
        exact not_lt_of_ge (hsv ▸ hs_min u (Finset.mem_insert_of_mem hu)) hadj.2.2
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le g
    · have hsub₁ : U.filter (fun u ↦ (scaleDigraph m_max ℓ κ).Adj u v) ⊆
          univ.filter (fun w ↦ ρ s ≤ ρ w ∧ H.Adj v w) := by
        intro u hu
        rw [mem_filter] at hu ⊢
        rw [scaleDigraph_adj_iff] at hu
        exact ⟨mem_univ u, hs_min u (Finset.mem_insert_of_mem hu.1), hu.2.2.1.symm⟩
      have hpeel : #(univ.filter (fun w ↦ ρ s ≤ ρ w ∧ H.Adj v w)) ≤
          #(univ.filter (fun w ↦ ρ s ≤ ρ w ∧ H.Adj s w)) :=
        greedyPeelOrder_deg_le H (hs_min v (Finset.mem_insert_self v U))
      have hsub₂ : univ.filter (fun w ↦ ρ s ≤ ρ w ∧ H.Adj s w) ⊆
          univ.filter (fun w ↦ (scaleDigraph m_max ℓ κ).Adj s w) := by
        intro w hw
        rw [mem_filter] at hw ⊢
        refine ⟨mem_univ w, scaleDigraph_adj_iff.mpr ⟨hκ1, hw.2.2, ?_⟩⟩
        exact lt_of_le_of_ne hw.2.1 fun heq ↦ hw.2.2.ne (ρ.injective heq)
      have hout : #(univ.filter (fun w ↦ (scaleDigraph m_max ℓ κ).Adj s w)) =
          (scaleDigraph m_max ℓ κ).outDegree s :=
        ((scaleDigraph m_max ℓ κ).outDegree_eq_card_filter s).symm
      calc #(U.filter (fun u ↦ (scaleDigraph m_max ℓ κ).Adj u v))
          ≤ #(univ.filter (fun w ↦ ρ s ≤ ρ w ∧ H.Adj v w)) := Finset.card_le_card hsub₁
        _ ≤ #(univ.filter (fun w ↦ ρ s ≤ ρ w ∧ H.Adj s w)) := hpeel
        _ ≤ #(univ.filter (fun w ↦ (scaleDigraph m_max ℓ κ).Adj s w)) :=
            Finset.card_le_card hsub₂
        _ = (scaleDigraph m_max ℓ κ).outDegree s := hout
        _ ≤ g := hdeg s hsU

private lemma sq_rel_diff_le_of_isScaleEdge {ι_K : Type*} {K : ι_K → ℕ}
    {m_max : ℕ} (hm : 2 ≤ m_max) {ℓ : PMF (Hypergrid K)} {κ : ℕ} {x y : Hypergrid K}
    (hscale : isScaleEdge m_max ℓ κ x y) :
    ((ℓ.toProbDist x - ℓ.toProbDist y) / ℓ.toProbDist x) ^ 2 ≤
      4 * (m_max : ℝ) ^ (-(2 * (κ : ℤ)) + 4) := by
  obtain ⟨hx_pos, hy_pos⟩ := pos_of_isEvenEdge hscale.2.1
  have hm_real : (2 : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast hm
  have hm_ne : (m_max : ℝ) ≠ 0 := by linarith
  have hmax_le : max (ℓ.toProbDist x) (ℓ.toProbDist y) ≤
      ((m_max : ℝ) + 1) * ℓ.toProbDist x := by
    rcases le_or_gt (ℓ.toProbDist y) (ℓ.toProbDist x) with hle | hgt
    · rw [max_eq_left hle]; nlinarith
    · rw [max_eq_right hgt.le]
      have hw := hscale.2.1.2.2
      rw [edgeWeight_def, max_eq_right hgt.le, abs_of_neg (sub_neg.mpr hgt), neg_sub] at hw
      have hmul := (div_lt_div_iff₀ hy_pos (by positivity : (0 : ℝ) < (m_max : ℝ) + 1)).mp hw
      linarith
  have hmax_pos : 0 < max (ℓ.toProbDist x) (ℓ.toProbDist y) :=
    lt_of_lt_of_le hx_pos (le_max_left _ _)
  have habs_le : |ℓ.toProbDist x - ℓ.toProbDist y| / ℓ.toProbDist x ≤
      2 * (m_max : ℝ) ^ (-(κ : ℤ) + 2) := by
    calc |ℓ.toProbDist x - ℓ.toProbDist y| / ℓ.toProbDist x
        = edgeWeight ℓ x y * (max (ℓ.toProbDist x) (ℓ.toProbDist y) / ℓ.toProbDist x) := by
          rw [edgeWeight_def]; field_simp [hx_pos.ne', hmax_pos.ne']
      _ ≤ (m_max : ℝ) ^ (-(κ : ℤ) + 1) * ((m_max : ℝ) + 1) :=
          mul_le_mul hscale.2.2.2 ((div_le_iff₀ hx_pos).mpr hmax_le) (by positivity) (by positivity)
      _ ≤ (m_max : ℝ) ^ (-(κ : ℤ) + 1) * (2 * (m_max : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 * (m_max : ℝ) ^ (-(κ : ℤ) + 2) := by
          have hexp : -(κ : ℤ) + 1 + 1 = -(κ : ℤ) + 2 := by ring
          rw [mul_comm (2 : ℝ) (m_max : ℝ), ← mul_assoc, ← zpow_add_one₀ hm_ne, hexp, mul_comm]
  have hsq : ((ℓ.toProbDist x - ℓ.toProbDist y) / ℓ.toProbDist x) ^ 2 ≤
      (2 * (m_max : ℝ) ^ (-(κ : ℤ) + 2)) ^ 2 := by
    rw [← sq_abs, abs_div, abs_of_pos hx_pos]
    exact pow_le_pow_left₀ (by positivity) habs_le 2
  refine hsq.trans_eq ?_
  have hexp2 : (-(κ : ℤ) + 2) + (-(κ : ℤ) + 2) = -(2 * (κ : ℤ)) + 4 := by ring
  rw [mul_pow, sq ((m_max : ℝ) ^ (-(κ : ℤ) + 2)), ← zpow_add₀ hm_ne, hexp2]
  norm_num

private lemma sq_rel_diff_le_of_isEvenEdge {ι_K : Type*} {K : ι_K → ℕ}
    {m_max : ℕ} (hm : 2 ≤ m_max) {ℓ : PMF (Hypergrid K)} {x y : Hypergrid K}
    (heven : isEvenEdge m_max ℓ x y) :
    ((ℓ.toProbDist x - ℓ.toProbDist y) / ℓ.toProbDist x) ^ 2 ≤ (m_max : ℝ) ^ 2 := by
  obtain ⟨hx_pos, hy_pos⟩ := pos_of_isEvenEdge heven
  have hm_real : (2 : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast hm
  have habs : |ℓ.toProbDist x - ℓ.toProbDist y| / ℓ.toProbDist x ≤ (m_max : ℝ) := by
    rcases le_or_gt (ℓ.toProbDist y) (ℓ.toProbDist x) with hle | hgt
    · rw [abs_of_nonneg (sub_nonneg.mpr hle), div_le_iff₀ hx_pos]; nlinarith
    · have hw := heven.2.2
      rw [edgeWeight_def, max_eq_right hgt.le, abs_of_neg (sub_neg.mpr hgt), neg_sub] at hw
      have hmul := (div_lt_div_iff₀ hy_pos (by positivity : (0 : ℝ) < (m_max : ℝ) + 1)).mp hw
      rw [abs_of_neg (sub_neg.mpr hgt), neg_sub, div_le_iff₀ hx_pos]
      linarith
  rw [← sq_abs, abs_div, abs_of_pos hx_pos]
  exact pow_le_pow_left₀ (by positivity) habs 2

/-- Finite-sum form of the outdegree upper bound on the squared relative differences along
`nonZeroDigraph m_max ℓ`, over any finite scale set `S_κ` containing all active scales. -/
theorem lemma3_5_finset {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] {m_max : ℕ} (hm : 2 ≤ m_max) (hK : ∀ i, K i ≤ m_max)
    (ℓ : PMF (Hypergrid K)) [DecidableRel (nonZeroDigraph m_max ℓ).Adj]
    (x : Hypergrid K) (S_κ : Finset ℕ)
    (hS_κ : ∀ κ : ℕ, scaleDigraph m_max ℓ κ ≠ ⊥ → κ ∈ S_κ) :
    ∑ i : ι_K, ∑ b ∈ univ.filter (fun b : ZMod (K i) ↦
        (nonZeroDigraph m_max ℓ).Adj x (coordUpdate x i b)),
      ((ℓ.toProbDist x - ℓ.toProbDist (coordUpdate x i b)) / ℓ.toProbDist x) ^ 2 ≤
    (m_max : ℝ) ^ 3 * ((unevenDigraph m_max ℓ).outDegree x : ℝ) +
      ∑ κ ∈ S_κ, if 1 ≤ κ then
        4 * (m_max : ℝ) ^ (-(2 * (κ : ℤ)) + 4) * ((scaleDigraph m_max ℓ κ).outDegree x : ℝ)
      else 0 := by
  classical
  let f (i : ι_K) (b : ZMod (K i)) : ℝ :=
    ((ℓ.toProbDist x - ℓ.toProbDist (coordUpdate x i b)) / ℓ.toProbDist x) ^ 2
  have hf_nn (i : ι_K) (b : ZMod (K i)) : 0 ≤ f i b := sq_nonneg _
  let Bu (i : ι_K) := univ.filter fun b : ZMod (K i) ↦
    (unevenDigraph m_max ℓ).Adj x (coordUpdate x i b)
  let Br (i : ι_K) := univ.filter fun b : ZMod (K i) ↦
    (remDigraph m_max ℓ).Adj x (coordUpdate x i b)
  let Bs (κ : ℕ) (i : ι_K) := univ.filter fun b : ZMod (K i) ↦
    (scaleDigraph m_max ℓ κ).Adj x (coordUpdate x i b)
  have hsplit_i (i : ι_K) :
      ∑ b ∈ univ.filter (fun b : ZMod (K i) ↦
          (nonZeroDigraph m_max ℓ).Adj x (coordUpdate x i b)), f i b ≤
        (∑ b ∈ Bu i, f i b) + (∑ b ∈ Br i, f i b) + ∑ κ ∈ S_κ, ∑ b ∈ Bs κ i, f i b := by
    rw [Finset.sum_filter]
    have hpt : ∀ b : ZMod (K i),
        (if (nonZeroDigraph m_max ℓ).Adj x (coordUpdate x i b) then f i b else 0) ≤
          (if (unevenDigraph m_max ℓ).Adj x (coordUpdate x i b) then f i b else 0) +
          (if (remDigraph m_max ℓ).Adj x (coordUpdate x i b) then f i b else 0) +
          ∑ κ ∈ S_κ, (if (scaleDigraph m_max ℓ κ).Adj x (coordUpdate x i b) then f i b else 0) := by
      intro b
      by_cases hnz : (nonZeroDigraph m_max ℓ).Adj x (coordUpdate x i b)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hnz h]
        rw [nonZeroDigraph_adj_iff] at hnz
        have hsum_nn : 0 ≤ ∑ κ ∈ S_κ,
            (if (scaleDigraph m_max ℓ κ).Adj x (coordUpdate x i b) then f i b else 0) :=
          Finset.sum_nonneg fun κ _ ↦ by
            by_cases hc : (scaleDigraph m_max ℓ κ).Adj x (coordUpdate x i b)
            · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]; exact hf_nn i b
            · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]
        have hu_nn :
            0 ≤ if (unevenDigraph m_max ℓ).Adj x (coordUpdate x i b) then f i b else 0 := by
          by_cases hc : (unevenDigraph m_max ℓ).Adj x (coordUpdate x i b)
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]; exact hf_nn i b
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]
        have hr_nn : 0 ≤ if (remDigraph m_max ℓ).Adj x (coordUpdate x i b) then f i b else 0 := by
          by_cases hc : (remDigraph m_max ℓ).Adj x (coordUpdate x i b)
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]; exact hf_nn i b
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]
        rcases hnz with (hu | hr) | ⟨κ, hκ⟩
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h]; linarith
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hr h]; linarith
        · have hκmem : κ ∈ S_κ := hS_κ κ fun hbot ↦ by rw [hbot] at hκ; exact hκ
          have hle : f i b ≤ ∑ κ' ∈ S_κ,
              (if (scaleDigraph m_max ℓ κ').Adj x (coordUpdate x i b) then f i b else 0) := by
            let fn : ℕ → ℝ := fun κ' ↦
              if (scaleDigraph m_max ℓ κ').Adj x (coordUpdate x i b) then f i b else 0
            have h1 := Finset.single_le_sum (f := fn)
              (fun κ' _ ↦ by
                dsimp only [fn]
                by_cases hc : (scaleDigraph m_max ℓ κ').Adj x (coordUpdate x i b)
                · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]; exact hf_nn i b
                · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]) hκmem
            dsimp only [fn] at h1
            rwa [ite_eq_left_iff.mpr fun h ↦ absurd hκ h] at h1
          linarith
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnz]
        refine add_nonneg (add_nonneg ?_ ?_) (Finset.sum_nonneg fun κ' _ ↦ ?_)
        · by_cases hc : (unevenDigraph m_max ℓ).Adj x (coordUpdate x i b)
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]; exact hf_nn i b
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]
        · by_cases hc : (remDigraph m_max ℓ).Adj x (coordUpdate x i b)
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]; exact hf_nn i b
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]
        · by_cases hc : (scaleDigraph m_max ℓ κ').Adj x (coordUpdate x i b)
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]; exact hf_nn i b
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]
    calc ∑ b : ZMod (K i), _
        ≤ ∑ b : ZMod (K i), _ := Finset.sum_le_sum fun b _ ↦ hpt b
      _ = (∑ b ∈ Bu i, f i b) + (∑ b ∈ Br i, f i b) +
            ∑ κ ∈ S_κ, ∑ b ∈ Bs κ i, f i b := by
          simp only [Finset.sum_add_distrib, Bu, Br, Bs, Finset.sum_filter]
          rw [Finset.sum_comm]
  have hBu_bound : ∑ i : ι_K, ∑ b ∈ Bu i, f i b ≤
      ((unevenDigraph m_max ℓ).outDegree x : ℝ) := by
    have h1 : ∀ i : ι_K, ∀ b ∈ Bu i, f i b ≤ 1 := by
      intro i b hb
      rw [mem_filter] at hb
      have hlt : ℓ.toProbDist (coordUpdate x i b) < ℓ.toProbDist x := hb.2.2
      have hx_pos : 0 < ℓ.toProbDist x := lt_of_le_of_lt (ℓ.toProbDist_nonneg _) hlt
      have hy_nn : 0 ≤ ℓ.toProbDist (coordUpdate x i b) := ℓ.toProbDist_nonneg _
      have hdiv : |(ℓ.toProbDist x - ℓ.toProbDist (coordUpdate x i b)) / ℓ.toProbDist x| ≤ 1 := by
        rw [abs_div, abs_of_pos hx_pos, abs_of_pos (sub_pos.mpr hlt), div_le_one hx_pos]
        linarith
      nlinarith [sq_abs ((ℓ.toProbDist x - ℓ.toProbDist (coordUpdate x i b)) / ℓ.toProbDist x),
        abs_nonneg ((ℓ.toProbDist x - ℓ.toProbDist (coordUpdate x i b)) / ℓ.toProbDist x)]
    calc ∑ i : ι_K, ∑ b ∈ Bu i, f i b
        ≤ ∑ i : ι_K, ∑ _b ∈ Bu i, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum (h1 i)
      _ = ((∑ i : ι_K, #(Bu i) : ℕ) : ℝ) := by simp
      _ = ((unevenDigraph m_max ℓ).outDegree x : ℝ) := by
          congr 1
          exact sum_card_coordUpdate_eq_outDegree (unevenDigraph m_max ℓ) x (fun _ hy ↦ hy.1.1)
  have hBr_bound : ∑ i : ι_K, ∑ b ∈ Br i, f i b ≤
      ((m_max : ℝ) - 1) * (m_max : ℝ) ^ 2 * ((unevenDigraph m_max ℓ).outDegree x : ℝ) := by
    have hm_real : (2 : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast hm
    have hper_i : ∀ i : ι_K, ∑ b ∈ Br i, f i b ≤
        ((m_max : ℝ) - 1) * (m_max : ℝ) ^ 2 * (#(Bu i) : ℝ) := by
      intro i
      by_cases hne : (Br i).Nonempty
      · obtain ⟨b₀, hb₀⟩ := hne
        rw [mem_filter] at hb₀
        obtain ⟨c₀, hc₀⟩ := hasUnevenOutAlong_of_remDigraph_adj hb₀.2
        have hBu_pos : (1 : ℝ) ≤ (#(Bu i) : ℝ) :=
          mod_cast Finset.card_pos.mpr ⟨c₀, mem_filter.mpr ⟨mem_univ c₀, hc₀⟩⟩
        have hBr_sub : Br i ⊆ univ.erase (x i) := by
          intro b hb
          rw [mem_filter] at hb
          exact Finset.mem_erase.mpr
            ⟨((remDigraph_adj_coordUpdate_iff m_max ℓ x i b).mp hb.2).1.symm, mem_univ b⟩
        have hBr_card : (#(Br i) : ℝ) ≤ (m_max : ℝ) - 1 := by
          have hcard_le : #(Br i) ≤ K i - 1 :=
            (Finset.card_le_card hBr_sub).trans_eq (by simp [ZMod.card])
          have h1 : (#(Br i) : ℝ) ≤ ((m_max - 1 : ℕ) : ℝ) :=
            mod_cast hcard_le.trans (Nat.sub_le_sub_right (hK i) 1)
          rwa [Nat.cast_sub (by omega : 1 ≤ m_max), Nat.cast_one] at h1
        calc ∑ b ∈ Br i, f i b
            ≤ ∑ _b ∈ Br i, (m_max : ℝ) ^ 2 :=
              Finset.sum_le_sum fun b hb ↦ sq_rel_diff_le_of_isEvenEdge hm
                ((remDigraph_adj_coordUpdate_iff m_max ℓ x i b).mp (mem_filter.mp hb).2).2.1
          _ = (#(Br i) : ℝ) * (m_max : ℝ) ^ 2 := by simp
          _ ≤ ((m_max : ℝ) - 1) * (m_max : ℝ) ^ 2 * 1 := by nlinarith
          _ ≤ ((m_max : ℝ) - 1) * (m_max : ℝ) ^ 2 * (#(Bu i) : ℝ) :=
              mul_le_mul_of_nonneg_left hBu_pos (by nlinarith)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
        exact mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (Nat.cast_nonneg _)
    calc ∑ i : ι_K, ∑ b ∈ Br i, f i b
        ≤ ∑ i : ι_K, ((m_max : ℝ) - 1) * (m_max : ℝ) ^ 2 * (#(Bu i) : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ hper_i i
      _ = ((m_max : ℝ) - 1) * (m_max : ℝ) ^ 2 * ((∑ i : ι_K, #(Bu i) : ℕ) : ℝ) := by
          rw [← Finset.mul_sum, Nat.cast_sum]
      _ = ((m_max : ℝ) - 1) * (m_max : ℝ) ^ 2 * ((unevenDigraph m_max ℓ).outDegree x : ℝ) := by
          congr 2
          exact sum_card_coordUpdate_eq_outDegree (unevenDigraph m_max ℓ) x (fun _ hy ↦ hy.1.1)
  have hBs_bound : ∀ κ ∈ S_κ, ∑ i : ι_K, ∑ b ∈ Bs κ i, f i b ≤
      if 1 ≤ κ then
        4 * (m_max : ℝ) ^ (-(2 * (κ : ℤ)) + 4) * ((scaleDigraph m_max ℓ κ).outDegree x : ℝ)
      else 0 := by
    intro κ _
    split_ifs with hκ1
    · calc ∑ i : ι_K, ∑ b ∈ Bs κ i, f i b
          ≤ ∑ i : ι_K, ∑ _b ∈ Bs κ i, 4 * (m_max : ℝ) ^ (-(2 * (κ : ℤ)) + 4) := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun b hb ↦ ?_
            rw [mem_filter, scaleDigraph_adj_iff, scaleCleanGraph_adj_coordUpdate_iff] at hb
            exact sq_rel_diff_le_of_isScaleEdge hm hb.2.2.1.2.1
        _ = 4 * (m_max : ℝ) ^ (-(2 * (κ : ℤ)) + 4) * ((∑ i : ι_K, #(Bs κ i) : ℕ) : ℝ) := by
            simp [Finset.mul_sum, mul_comm]
        _ = 4 * (m_max : ℝ) ^ (-(2 * (κ : ℤ)) + 4) *
              ((scaleDigraph m_max ℓ κ).outDegree x : ℝ) := by
            congr 1
            exact_mod_cast sum_card_coordUpdate_eq_outDegree (scaleDigraph m_max ℓ κ) x
              (fun y hy ↦ by
                rw [scaleDigraph_adj_iff, scaleCleanGraph_adj_iff] at hy
                rcases hy with ⟨_, ⟨_, _, _, _, hs, _⟩, _⟩; exact hs.2.1.1)
    · have hκ0 : κ = 0 := by omega
      subst hκ0; simp [Bs]
  have hm_real : (2 : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast hm
  have hcoeff : 1 + ((m_max : ℝ) - 1) * (m_max : ℝ) ^ 2 ≤ (m_max : ℝ) ^ 3 := by nlinarith
  have hod_nn : (0 : ℝ) ≤ ((unevenDigraph m_max ℓ).outDegree x : ℝ) := Nat.cast_nonneg _
  have hmain : ∑ i : ι_K, ∑ b ∈ univ.filter (fun b : ZMod (K i) ↦
        (nonZeroDigraph m_max ℓ).Adj x (coordUpdate x i b)), f i b ≤
      (m_max : ℝ) ^ 3 * ((unevenDigraph m_max ℓ).outDegree x : ℝ) +
        ∑ κ ∈ S_κ, if 1 ≤ κ then
          4 * (m_max : ℝ) ^ (-(2 * (κ : ℤ)) + 4) * ((scaleDigraph m_max ℓ κ).outDegree x : ℝ)
        else 0 := by
    calc ∑ i : ι_K, ∑ b ∈ univ.filter (fun b : ZMod (K i) ↦
            (nonZeroDigraph m_max ℓ).Adj x (coordUpdate x i b)), f i b
        ≤ ∑ i : ι_K, ((∑ b ∈ Bu i, f i b) + (∑ b ∈ Br i, f i b) +
            ∑ κ ∈ S_κ, ∑ b ∈ Bs κ i, f i b) := Finset.sum_le_sum fun i _ ↦ hsplit_i i
      _ = (∑ i : ι_K, ∑ b ∈ Bu i, f i b) + (∑ i : ι_K, ∑ b ∈ Br i, f i b) +
            ∑ κ ∈ S_κ, ∑ i : ι_K, ∑ b ∈ Bs κ i, f i b := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm]
      _ ≤ ((unevenDigraph m_max ℓ).outDegree x : ℝ) +
            ((m_max : ℝ) - 1) * (m_max : ℝ) ^ 2 * ((unevenDigraph m_max ℓ).outDegree x : ℝ) +
            ∑ κ ∈ S_κ, if 1 ≤ κ then
              4 * (m_max : ℝ) ^ (-(2 * (κ : ℤ)) + 4) * ((scaleDigraph m_max ℓ κ).outDegree x : ℝ)
            else 0 := add_le_add (add_le_add hBu_bound hBr_bound) (Finset.sum_le_sum hBs_bound)
      _ ≤ (m_max : ℝ) ^ 3 * ((unevenDigraph m_max ℓ).outDegree x : ℝ) +
            ∑ κ ∈ S_κ, if 1 ≤ κ then
              4 * (m_max : ℝ) ^ (-(2 * (κ : ℤ)) + 4) * ((scaleDigraph m_max ℓ κ).outDegree x : ℝ)
            else 0 := by nlinarith
  convert hmain using 2

/-- Outdegree upper bound on the sum of squared relative probability differences over all outgoing
arcs of `nonZeroDigraph m_max ℓ` at `x`. -/
theorem lemma3_5 {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] {m_max : ℕ} (hm : 2 ≤ m_max) (hK : ∀ i, K i ≤ m_max)
    (ℓ : PMF (Hypergrid K)) [DecidableRel (nonZeroDigraph m_max ℓ).Adj] (x : Hypergrid K) :
    ∑ i : ι_K, ∑ b ∈ univ.filter (fun b : ZMod (K i) ↦
        (nonZeroDigraph m_max ℓ).Adj x (coordUpdate x i b)),
      ((ℓ.toProbDist x - ℓ.toProbDist (coordUpdate x i b)) / ℓ.toProbDist x) ^ 2 ≤
    (m_max : ℝ) ^ 3 * ((unevenDigraph m_max ℓ).outDegree x : ℝ) +
      ∑' κ : ℕ, if 1 ≤ κ then
        4 * (m_max : ℝ) ^ (-(2 * (κ : ℤ)) + 4) * ((scaleDigraph m_max ℓ κ).outDegree x : ℝ)
      else 0 := by
  obtain ⟨K_max, hK_max⟩ := exists_scaleDigraph_eq_bot_of_gt m_max ℓ
  let S_κ := Finset.range (K_max + 1)
  have hS_κ : ∀ κ : ℕ, scaleDigraph m_max ℓ κ ≠ ⊥ → κ ∈ S_κ := fun κ hne ↦
    Finset.mem_range.mpr (by by_contra hge; exact hne (hK_max κ (by omega)))
  have htsum : (∑' κ : ℕ, if 1 ≤ κ then
      4 * (m_max : ℝ) ^ (-(2 * (κ : ℤ)) + 4) * ((scaleDigraph m_max ℓ κ).outDegree x : ℝ)
      else 0) =
      ∑ κ ∈ S_κ, if 1 ≤ κ then
        4 * (m_max : ℝ) ^ (-(2 * (κ : ℤ)) + 4) * ((scaleDigraph m_max ℓ κ).outDegree x : ℝ)
      else 0 :=
    tsum_eq_sum fun κ hnotmem ↦ by
      rw [hK_max κ (by simpa [S_κ] using hnotmem)]; simp
  rw [htsum]; exact lemma3_5_finset hm hK ℓ x S_κ hS_κ

/-- If `z` has an outgoing arc in `scaleDigraph m_max ℓ κ` along coordinate `i`, then `z` has no
outgoing uneven arc along `i`, and hence $\ell(z) \le (m_{\max} + 1)\,\ell(z^{(i) \to d})$ for
every $d \in \mathbb{Z}_{K_i}$. -/
theorem prob_le_mul_of_scaleDigraph_adj {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K]
    {K : ι_K → ℕ} [∀ i, NeZero (K i)] {m_max : ℕ} {ℓ : PMF (Hypergrid K)} {κ : ℕ}
    {z : Hypergrid K} {i : ι_K} {b : ZMod (K i)}
    (hadj : (scaleDigraph m_max ℓ κ).Adj z (coordUpdate z i b)) (d : ZMod (K i)) :
    ℓ.toProbDist z ≤ ((m_max : ℝ) + 1) * ℓ.toProbDist (coordUpdate z i d) := by
  rw [scaleDigraph_adj_iff, scaleCleanGraph_adj_coordUpdate_iff] at hadj
  have hnx : ¬ hasUnevenOutAlong m_max ℓ z i := hadj.2.1.2.2.1
  let w := coordUpdate z i d
  have hz_nn : 0 ≤ ℓ.toProbDist z := ℓ.toProbDist_nonneg z
  have hw_nn : 0 ≤ ℓ.toProbDist w := ℓ.toProbDist_nonneg w
  have hm_nn : (0 : ℝ) ≤ (m_max : ℝ) := Nat.cast_nonneg m_max
  by_cases hzd : z i = d
  · rw [show coordUpdate z i d = z by rw [← hzd]; exact coordUpdate_eq_self z i]; nlinarith
  · rcases le_or_gt (ℓ.toProbDist z) (ℓ.toProbDist w) with hle | hgt
    · change ℓ.toProbDist z ≤ ((m_max : ℝ) + 1) * ℓ.toProbDist w; nlinarith
    · have hnot_adj : ¬ (unevenDigraph m_max ℓ).Adj z w := fun hu ↦ hnx ⟨d, hu⟩
      have hadj_H : (hypergridGraph K).Adj z w :=
        (hypergridGraph_adj_coordUpdate_iff z i d).mpr hzd
      have hnot_uneven : ¬ isUnevenEdge m_max ℓ z w := fun h ↦ hnot_adj ⟨h, hgt⟩
      rw [isUnevenEdge_iff, not_and_or, not_and_or] at hnot_uneven
      rcases hnot_uneven with hna | hne | hlt
      · exact absurd hadj_H hna
      · exact absurd hgt.ne' hne
      · push Not at hlt
        have hz_pos : 0 < ℓ.toProbDist z := lt_of_le_of_lt hw_nn hgt
        rw [edgeWeight_def, max_eq_left hgt.le, abs_of_pos (sub_pos.mpr hgt)] at hlt
        have hmul := (div_lt_div_iff₀ hz_pos (by positivity : (0 : ℝ) < (m_max : ℝ) + 1)).mp hlt
        linarith

end DegreeAndRatioBounds

end Papers.arxiv_2302_09013
