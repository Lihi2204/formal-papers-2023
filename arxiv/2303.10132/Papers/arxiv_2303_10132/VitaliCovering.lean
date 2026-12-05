module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Javad Nazarian Sarkooh, Azam Ehsani,
Zeynal Pashaei, and Roghayeh Abdi, "Variational principle for neutralized Bowen topological
entropy on subsets of non-autonomous dynamical systems", arXiv:2303.10132 (v1),
https://arxiv.org/abs/2303.10132. Original paper copyright (c) 2023 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Topology.Order.Compact

/-!
# Vitali $5r$ Covering Lemma for Open-Ball Overlap Index Sets

For an indexed family of open balls $\{B(x_i, r)\}_{i \in I}$ of common radius $r > 0$ in a
compact pseudometric space $X$, this module defines the overlap index sets
$I(i) = \{j \in I : B(x_i, r) \cap B(x_j, r) \neq \emptyset\}$ (`ballOverlapIndexSet`) and
their subset-restricted counterparts (`ballOverlapIndexSetOn`), proves the finite Vitali
$5r$ covering lemma extracting a finite subset $J$ whose overlap index sets are pairwise disjoint
and whose $5r$-enlarged balls cover $\bigcup_{i \in I} B(x_i, r)$, and establishes a concrete
counterexample on the compact metric interval $[0, 20]$ refuting the typographical non-emptiness
condition $I(i) \cap I(j) \neq \emptyset$.

## Main declarations

- `ballOverlapIndexSet`, `ballOverlapIndexSetOn`: open-ball overlap index sets
  over an arbitrary index type and restricted to a subset $S \subseteq \iota$.
- `self_mem_ballOverlapIndexSet`, `mem_ballOverlapIndexSet_comm`,
  `dist_lt_two_mul_of_mem_ballOverlapIndexSet`,
  `mem_ballOverlapIndexSetOn_of_mem_ball`: reflexivity, symmetry, center-distance bound,
  and witness-membership API for overlap index sets.
- `exists_finset_pairwiseDisjoint_ballOverlapIndexSet_cover_five_mul`: finite Vitali $5r$
  covering lemma on compact pseudometric spaces with pairwise disjoint overlap index sets.
- `exists_finset_subset_pairwiseDisjoint_ballOverlapIndexSetOn_cover_five_mul`:
  subset-indexed Vitali $5r$ covering corollary yielding `(J : Set ι) ⊆ S`, pairwise disjointness
  of `ballOverlapIndexSetOn S x r` on `J`, and the $5r$ ball cover of $\bigcup_{i \in S} B(x_i, r)$.
- `vitaliCounterexampleCenters`, `vitali_nonempty_inter_counterexample`,
  `not_forall_vitali_nonempty_inter_cover_five_mul`: explicit counterexample on the
  compact connected metric interval $[0, 20]$ refuting the unrepaired condition
  $I(i) \cap I(j) \neq \emptyset$.

## Source correspondence

- `arXiv:2303.10132v1`, Section 3, Lemma 3.1 (`\label{lemmaj}`, citing T. Wang 2021
  `[TW, Lemma 6.3]`) and its application in the proof of Theorem 3.2.

## Formalization Notes

- In `arXiv:2303.10132v1`, Section 3, Lemma 3.1 (`\label{lemmaj}`, lines 319--322) and line 345 in
  the proof of Theorem 3.2 write $I(i) \cap I(j) \neq \emptyset$ for distinct
  $i \neq j$ in $J$, a typographical inversion of the pairwise disjointness relation
  $I(i) \cap I(j) = \emptyset$ from `[TW, Lemma 6.3]` that is immediately used as pairwise
  disjointness at line 350 to bound $\sum_{j \in J} \sum_{i \in I_m^t(j)} c_i \le
  \sum_{i \in I_m^t} c_i$. On the compact metric space $[0, 20]$ with $r = 1$ and two ball centers
  $x_0 = 0$, $x_1 = 20$, no finite subset $J \subseteq \{0, 1\}$ satisfies both
  $I(i) \cap I(j) \neq \emptyset$ for $i \neq j$ and
  $\bigcup_i B(x_i, 1) \subseteq \bigcup_{j \in J} B(x_j, 5)$
  (`vitali_nonempty_inter_counterexample`,
  `not_forall_vitali_nonempty_inter_cover_five_mul`). The intended pairwise-disjoint
  Vitali $5r$ covering lemma holds unconditionally
  (`exists_finset_pairwiseDisjoint_ballOverlapIndexSet_cover_five_mul`).
-/

@[expose] public section

namespace Papers.arxiv_2303_10132

/-! ### Overlap Index Sets for Families of Open Balls -/

section OverlapIndexSet

variable {X I ι : Type*} [PseudoMetricSpace X]

/-- Overlap index set $I(i) = \{j \in I : B(x_i, r) \cap B(x_j, r) \neq \emptyset\}$ of indices
whose open $r$-ball meets the open $r$-ball around $x_i$ in a pseudometric space. -/
def ballOverlapIndexSet (x : I → X) (r : ℝ) (i : I) : Set I :=
  {j : I | (Metric.ball (x i) r ∩ Metric.ball (x j) r).Nonempty}

/-- Definitional unfolding of `ballOverlapIndexSet`. -/
theorem ballOverlapIndexSet_def (x : I → X) (r : ℝ) (i : I) :
    ballOverlapIndexSet x r i =
      {j : I | (Metric.ball (x i) r ∩ Metric.ball (x j) r).Nonempty} :=
  rfl

/-- Membership characterization for `ballOverlapIndexSet`. -/
@[simp, grind =]
theorem mem_ballOverlapIndexSet_iff {x : I → X} {r : ℝ} {i j : I} :
    j ∈ ballOverlapIndexSet x r i ↔ (Metric.ball (x i) r ∩ Metric.ball (x j) r).Nonempty :=
  Iff.rfl

/-- Every index belongs to its own overlap index set when the radius $r$ is strictly positive. -/
theorem self_mem_ballOverlapIndexSet {x : I → X} {r : ℝ} {i : I} (hr : 0 < r) :
    i ∈ ballOverlapIndexSet x r i :=
  ⟨x i, Metric.mem_ball_self hr, Metric.mem_ball_self hr⟩

/-- Symmetry of membership in `ballOverlapIndexSet`. -/
theorem mem_ballOverlapIndexSet_comm {x : I → X} {r : ℝ} {i j : I} :
    j ∈ ballOverlapIndexSet x r i ↔ i ∈ ballOverlapIndexSet x r j := by
  simp only [mem_ballOverlapIndexSet_iff, Set.inter_comm]

/-- If $j \in I(i)$, the centers $x_i$ and $x_j$ lie at distance strictly less than $2r$. -/
theorem dist_lt_two_mul_of_mem_ballOverlapIndexSet {x : I → X} {r : ℝ} {i j : I}
    (h : j ∈ ballOverlapIndexSet x r i) : dist (x i) (x j) < 2 * r := by
  obtain ⟨y, hyi, hyj⟩ := h
  rw [Metric.mem_ball'] at hyi
  rw [Metric.mem_ball] at hyj
  linarith [dist_triangle (x i) y (x j)]

/-- For nonpositive radius $r \le 0$, every open $r$-ball is empty and `ballOverlapIndexSet` is
empty. -/
theorem ballOverlapIndexSet_eq_empty_of_nonpos {x : I → X} {r : ℝ} (hr : r ≤ 0) (i : I) :
    ballOverlapIndexSet x r i = ∅ := by
  ext j
  simp [Metric.ball_eq_empty.mpr hr]

/-- Subset-restricted overlap index set
$I_S(i) = \{j \in S : B(x_i, r) \cap B(x_j, r) \neq \emptyset\}$ for an index subset
$S \subseteq \iota$ in a pseudometric space. -/
def ballOverlapIndexSetOn (S : Set ι) (x : ι → X) (r : ℝ) (i : ι) : Set ι :=
  {j ∈ S | (Metric.ball (x i) r ∩ Metric.ball (x j) r).Nonempty}

/-- Definitional unfolding of `ballOverlapIndexSetOn`. -/
theorem ballOverlapIndexSetOn_def (S : Set ι) (x : ι → X) (r : ℝ) (i : ι) :
    ballOverlapIndexSetOn S x r i =
      {j ∈ S | (Metric.ball (x i) r ∩ Metric.ball (x j) r).Nonempty} :=
  rfl

/-- Membership characterization for `ballOverlapIndexSetOn`. -/
@[simp, grind =]
theorem mem_ballOverlapIndexSetOn_iff {S : Set ι} {x : ι → X} {r : ℝ} {i j : ι} :
    j ∈ ballOverlapIndexSetOn S x r i ↔
      j ∈ S ∧ (Metric.ball (x i) r ∩ Metric.ball (x j) r).Nonempty :=
  Iff.rfl

/-- `ballOverlapIndexSetOn` equals the intersection of $S$ with
`ballOverlapIndexSet`. -/
theorem ballOverlapIndexSetOn_eq_inter (S : Set ι) (x : ι → X) (r : ℝ) (i : ι) :
    ballOverlapIndexSetOn S x r i = S ∩ ballOverlapIndexSet x r i :=
  rfl

/-- Every element of `ballOverlapIndexSetOn S x r i` belongs to $S$. -/
theorem ballOverlapIndexSetOn_subset {S : Set ι} {x : ι → X} {r : ℝ} {i : ι} :
    ballOverlapIndexSetOn S x r i ⊆ S :=
  fun _ hj ↦ hj.1

/-- Over `Set.univ`, `ballOverlapIndexSetOn` reduces to `ballOverlapIndexSet`. -/
@[simp, grind =]
theorem ballOverlapIndexSetOn_univ (x : ι → X) (r : ℝ) (i : ι) :
    ballOverlapIndexSetOn Set.univ x r i = ballOverlapIndexSet x r i := by
  ext j
  simp

/-- Any index $i \in S$ belongs to `ballOverlapIndexSetOn S x r i` when $r > 0$. -/
theorem self_mem_ballOverlapIndexSetOn {S : Set ι} {x : ι → X} {r : ℝ} {i : ι}
    (hi : i ∈ S) (hr : 0 < r) : i ∈ ballOverlapIndexSetOn S x r i :=
  ⟨hi, self_mem_ballOverlapIndexSet hr⟩

/-- Symmetry of membership in `ballOverlapIndexSetOn` for indices in $S$. -/
theorem mem_ballOverlapIndexSetOn_comm {S : Set ι} {x : ι → X} {r : ℝ} {i j : ι}
    (hi : i ∈ S) (hj : j ∈ S) :
    j ∈ ballOverlapIndexSetOn S x r i ↔ i ∈ ballOverlapIndexSetOn S x r j := by
  simp only [mem_ballOverlapIndexSetOn_iff, Set.inter_comm]
  exact ⟨fun ⟨_, h⟩ ↦ ⟨hi, h⟩, fun ⟨_, h⟩ ↦ ⟨hj, h⟩⟩

/-- Point-witness criterion for membership in `ballOverlapIndexSetOn`. -/
theorem mem_ballOverlapIndexSetOn_of_mem_ball {S : Set ι} {x : ι → X} {r : ℝ} {i j : ι} {y : X}
    (hj : j ∈ S) (hyi : y ∈ Metric.ball (x i) r) (hyj : y ∈ Metric.ball (x j) r) :
    j ∈ ballOverlapIndexSetOn S x r i :=
  ⟨hj, y, hyi, hyj⟩

end OverlapIndexSet

/-! ### Repaired Vitali $5r$ Covering Lemma on Compact Pseudometric Spaces -/

section VitaliCovering

variable {X I ι : Type*} [PseudoMetricSpace X] [CompactSpace X]

private lemma finite_of_pairwiseDisjoint_ball {R : ℝ} (hR : 0 < R) {x : I → X} {T : Set I}
    (hT : T.PairwiseDisjoint fun i ↦ Metric.ball (x i) R) : T.Finite := by
  have hcov : (Set.univ : Set X) ⊆ ⋃ y : X, Metric.ball y R :=
    fun y _ ↦ Set.mem_iUnion.mpr ⟨y, Metric.mem_ball_self hR⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun y : X ↦ Metric.ball y R)
    (fun _ ↦ Metric.isOpen_ball) hcov
  have hmem : ∀ t : T, ∃ y : F, x t.1 ∈ Metric.ball y.1 R := by
    intro t
    simpa only [Set.mem_iUnion, Subtype.exists] using hF (Set.mem_univ (x t.1))
  choose f hf using hmem
  have hinj : Function.Injective f := by
    intro t₁ t₂ hft
    by_contra hne
    have h1 : (f t₁).1 ∈ Metric.ball (x t₁.1) R := Metric.mem_ball'.mp (hf t₁)
    have h2 : (f t₁).1 ∈ Metric.ball (x t₂.1) R := by
      rw [hft]
      exact Metric.mem_ball'.mp (hf t₂)
    exact Set.disjoint_left.mp (hT t₁.2 t₂.2 (Subtype.coe_ne_coe.mpr hne)) h1 h2
  have : Finite T := Finite.of_injective f hinj
  exact Set.toFinite T

/-- **Vitali $5r$ covering lemma for open-ball overlap index sets**: in a compact pseudometric
space $X$, for every radius $r > 0$ and indexed family of centers $x : I \to X$, there exists a
finite subset $J \subseteq I$ whose overlap index sets $I(i)$ are pairwise disjoint for distinct
$i, j \in J$ and whose $5r$-balls cover $\bigcup_{i \in I} B(x_i, r)$. -/
theorem exists_finset_pairwiseDisjoint_ballOverlapIndexSet_cover_five_mul
    {r : ℝ} (hr : 0 < r) (x : I → X) :
    ∃ J : Finset I,
      (∀ i ∈ J, ∀ j ∈ J, i ≠ j →
        ballOverlapIndexSet x r i ∩ ballOverlapIndexSet x r j = ∅) ∧
      (⋃ i : I, Metric.ball (x i) r) ⊆ ⋃ j ∈ J, Metric.ball (x j) (5 * r) := by
  have h2r : 0 < 2 * r := by linarith
  let P : Set (Set I) := {T | T.PairwiseDisjoint fun i ↦ Metric.ball (x i) (2 * r)}
  obtain ⟨T, hT_max⟩ : ∃ T, Maximal (· ∈ P) T := by
    refine zorn_subset P fun c hc_sub hc_chain ↦ ⟨⋃₀ c, ?_, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    intro i hi j hj hij
    obtain ⟨u, hu, hiu⟩ := hi
    obtain ⟨v, hv, hjv⟩ := hj
    rcases hc_chain.total hu hv with huv | hvu
    · exact hc_sub hv (huv hiu) hjv hij
    · exact hc_sub hu hiu (hvu hjv) hij
  have hT_fin : T.Finite := finite_of_pairwiseDisjoint_ball h2r hT_max.prop
  refine ⟨hT_fin.toFinset, ?_, ?_⟩
  · intro i hi j hj hij
    rw [Set.Finite.mem_toFinset] at hi hj
    rw [Set.eq_empty_iff_forall_notMem]
    rintro k ⟨hki, hkj⟩
    have hki' : x k ∈ Metric.ball (x i) (2 * r) := by
      rw [Metric.mem_ball']
      exact dist_lt_two_mul_of_mem_ballOverlapIndexSet hki
    have hkj' : x k ∈ Metric.ball (x j) (2 * r) := by
      rw [Metric.mem_ball']
      exact dist_lt_two_mul_of_mem_ballOverlapIndexSet hkj
    exact Set.disjoint_left.mp (hT_max.prop hi hj hij) hki' hkj'
  · intro z hz
    obtain ⟨i, hi_ball⟩ := Set.mem_iUnion.mp hz
    have h_inter : ∃ j ∈ T, ¬ Disjoint (Metric.ball (x i) (2 * r)) (Metric.ball (x j) (2 * r)) := by
      by_contra! h_all_disj
      have hi_notMem : i ∉ T := by
        intro hiT
        exact Set.disjoint_left.mp (h_all_disj i hiT)
          (Metric.mem_ball_self h2r) (Metric.mem_ball_self h2r)
      have h_ins : insert i T ∈ P :=
        hT_max.prop.insert fun j hj _ ↦ h_all_disj j hj
      exact hi_notMem (hT_max.mem_of_prop_insert h_ins)
    obtain ⟨j, hjT, h_not_disj⟩ := h_inter
    obtain ⟨w, hwi, hwj⟩ := Set.not_disjoint_iff.mp h_not_disj
    rw [Metric.mem_ball] at hi_ball hwi hwj
    refine Set.mem_iUnion₂.mpr ⟨j, hT_fin.mem_toFinset.mpr hjT, ?_⟩
    rw [Metric.mem_ball]
    have h1 : dist z (x j) ≤ dist z (x i) + dist (x i) (x j) := dist_triangle z (x i) (x j)
    have h2 : dist (x i) (x j) ≤ dist (x i) w + dist w (x j) := dist_triangle (x i) w (x j)
    rw [dist_comm (x i) w] at h2
    linarith

/-- Subset-indexed Vitali $5r$ covering lemma on a compact pseudometric space: given $r > 0$, an
index subset $S \subseteq \iota$, and centers $x : \iota \to X$, there exists a finite subset
$J \subseteq \iota$ contained in $S$ whose restricted overlap index sets
`ballOverlapIndexSetOn S x r` are pairwise disjoint and whose $5r$-balls cover
$\bigcup_{i \in S} B(x_i, r)$. -/
theorem exists_finset_subset_pairwiseDisjoint_ballOverlapIndexSetOn_cover_five_mul
    {r : ℝ} (hr : 0 < r) (S : Set ι) (x : ι → X) :
    ∃ J : Finset ι,
      (J : Set ι) ⊆ S ∧
      (∀ i ∈ J, ∀ j ∈ J, i ≠ j →
        ballOverlapIndexSetOn S x r i ∩ ballOverlapIndexSetOn S x r j = ∅) ∧
      (J : Set ι).PairwiseDisjoint (ballOverlapIndexSetOn S x r) ∧
      (⋃ i ∈ S, Metric.ball (x i) r) ⊆ ⋃ j ∈ J, Metric.ball (x j) (5 * r) := by
  obtain ⟨J₀, hJ₀_disj, hJ₀_cov⟩ :=
    exists_finset_pairwiseDisjoint_ballOverlapIndexSet_cover_five_mul hr (fun s : S ↦ x s.1)
  let J : Finset ι := J₀.map ⟨Subtype.val, Subtype.val_injective⟩
  have hJ_inter : ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
      ballOverlapIndexSetOn S x r i ∩ ballOverlapIndexSetOn S x r j = ∅ := by
    intro i hi j hj hij
    obtain ⟨si, hsi, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨sj, hsj, rfl⟩ := Finset.mem_map.mp hj
    have hsne : si ≠ sj := fun h ↦ hij (congrArg Subtype.val h)
    rw [Set.eq_empty_iff_forall_notMem]
    rintro k ⟨⟨hkS, hki⟩, ⟨_, hkj⟩⟩
    have hk_mem : (⟨k, hkS⟩ : S) ∈
        ballOverlapIndexSet (fun s : S ↦ x s.1) r si ∩
          ballOverlapIndexSet (fun s : S ↦ x s.1) r sj :=
      ⟨hki, hkj⟩
    rw [hJ₀_disj si hsi sj hsj hsne] at hk_mem
    exact hk_mem
  refine ⟨J, ?_, hJ_inter, ?_, ?_⟩
  · intro i hi
    obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp hi
    exact s.2
  · intro i hi j hj hij
    exact Set.disjoint_iff_inter_eq_empty.mpr (hJ_inter i hi j hj hij)
  · intro z hz
    obtain ⟨i, hiS, hzi⟩ := Set.mem_iUnion₂.mp hz
    have hz' : z ∈ ⋃ s : S, Metric.ball (x s.1) r :=
      Set.mem_iUnion.mpr ⟨⟨i, hiS⟩, hzi⟩
    obtain ⟨s, hsJ₀, hzs⟩ := Set.mem_iUnion₂.mp (hJ₀_cov hz')
    exact Set.mem_iUnion₂.mpr ⟨s.1, Finset.mem_map.mpr ⟨s, hsJ₀, rfl⟩, hzs⟩

end VitaliCovering

/-! ### Counterexample to the Unrepaired Non-Empty Intersection Condition -/

section Counterexample

/-- Two-point ball-center family $0 \mapsto 0$ and $1 \mapsto 20$ in the compact connected metric
interval $[0, 20] \subset \mathbb{R}$. -/
def vitaliCounterexampleCenters (i : Fin 2) : Set.Icc (0 : ℝ) 20 :=
  if i = 0 then ⟨0, by norm_num⟩ else ⟨20, by norm_num⟩

/-- Definitional unfolding of `vitaliCounterexampleCenters`. -/
theorem vitaliCounterexampleCenters_def (i : Fin 2) :
    vitaliCounterexampleCenters i = if i = 0 then ⟨0, by norm_num⟩ else ⟨20, by norm_num⟩ :=
  rfl

/-- Value of `vitaliCounterexampleCenters` at `0`. -/
@[simp, grind =]
theorem vitaliCounterexampleCenters_zero :
    vitaliCounterexampleCenters 0 = ⟨0, by norm_num⟩ :=
  rfl

/-- Value of `vitaliCounterexampleCenters` at `1`. -/
@[simp, grind =]
theorem vitaliCounterexampleCenters_one :
    vitaliCounterexampleCenters 1 = ⟨20, by norm_num⟩ :=
  rfl

/-- Distance between the two counterexample centers in $[0, 20]$ equals $20$. -/
theorem dist_vitaliCounterexampleCenters_zero_one :
    dist (vitaliCounterexampleCenters 0) (vitaliCounterexampleCenters 1) = 20 := by
  change dist (0 : ℝ) (20 : ℝ) = 20
  rw [Real.dist_eq]
  norm_num

/-- At radius $r = 1$, the overlap index sets of `vitaliCounterexampleCenters 0` and
`vitaliCounterexampleCenters 1` are disjoint. -/
theorem ballOverlapIndexSet_vitaliCounterexampleCenters_inter_eq_empty :
    ballOverlapIndexSet vitaliCounterexampleCenters 1 0 ∩
      ballOverlapIndexSet vitaliCounterexampleCenters 1 1 = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro k ⟨hk0, hk1⟩
  have h0 : dist (vitaliCounterexampleCenters 0) (vitaliCounterexampleCenters k) < 2 * 1 :=
    dist_lt_two_mul_of_mem_ballOverlapIndexSet hk0
  have h1 : dist (vitaliCounterexampleCenters 1) (vitaliCounterexampleCenters k) < 2 * 1 :=
    dist_lt_two_mul_of_mem_ballOverlapIndexSet hk1
  rw [dist_comm] at h1
  have htri : dist (vitaliCounterexampleCenters 0) (vitaliCounterexampleCenters 1) ≤
      dist (vitaliCounterexampleCenters 0) (vitaliCounterexampleCenters k) +
        dist (vitaliCounterexampleCenters k) (vitaliCounterexampleCenters 1) :=
    dist_triangle _ _ _
  rw [dist_vitaliCounterexampleCenters_zero_one] at htri
  linarith

/-- On the compact metric space $[0, 20]$ with $r = 1 > 0$ and two centers at $0$ and $20$, no
finite subset $J \subseteq \mathrm{Fin}\,2$ can simultaneously satisfy
$I(i) \cap I(j) \neq \emptyset$ for distinct $i, j \in J$ and cover $\bigcup_i B(x_i, 1)$ by
$\bigcup_{j \in J} B(x_j, 5 \cdot 1)$. -/
theorem vitali_nonempty_inter_counterexample :
    ¬ ∃ J : Finset (Fin 2),
      (∀ i ∈ J, ∀ j ∈ J, i ≠ j →
        (ballOverlapIndexSet vitaliCounterexampleCenters 1 i ∩
          ballOverlapIndexSet vitaliCounterexampleCenters 1 j).Nonempty) ∧
      (⋃ i : Fin 2, Metric.ball (vitaliCounterexampleCenters i) 1) ⊆
        ⋃ j ∈ J, Metric.ball (vitaliCounterexampleCenters j) (5 * 1) := by
  rintro ⟨J, hJ_inter, hJ_cov⟩
  have h0_mem : (0 : Fin 2) ∈ J := by
    have hx0 : vitaliCounterexampleCenters 0 ∈
        ⋃ i : Fin 2, Metric.ball (vitaliCounterexampleCenters i) 1 :=
      Set.mem_iUnion.mpr ⟨0, Metric.mem_ball_self one_pos⟩
    obtain ⟨j, hjJ, hj_ball⟩ := Set.mem_iUnion₂.mp (hJ_cov hx0)
    by_cases hj0 : j = 0
    · exact hj0 ▸ hjJ
    · have hj1 : j = 1 := Fin.ext (by omega)
      subst hj1
      rw [Metric.mem_ball, dist_vitaliCounterexampleCenters_zero_one] at hj_ball
      norm_num at hj_ball
  have h1_mem : (1 : Fin 2) ∈ J := by
    have hx1 : vitaliCounterexampleCenters 1 ∈
        ⋃ i : Fin 2, Metric.ball (vitaliCounterexampleCenters i) 1 :=
      Set.mem_iUnion.mpr ⟨1, Metric.mem_ball_self one_pos⟩
    obtain ⟨j, hjJ, hj_ball⟩ := Set.mem_iUnion₂.mp (hJ_cov hx1)
    by_cases hj1 : j = 1
    · exact hj1 ▸ hjJ
    · have hj0 : j = 0 := Fin.ext (by omega)
      subst hj0
      rw [Metric.mem_ball, dist_comm, dist_vitaliCounterexampleCenters_zero_one] at hj_ball
      norm_num at hj_ball
  have hne : (ballOverlapIndexSet vitaliCounterexampleCenters 1 0 ∩
      ballOverlapIndexSet vitaliCounterexampleCenters 1 1).Nonempty :=
    hJ_inter 0 h0_mem 1 h1_mem (by decide)
  rw [ballOverlapIndexSet_vitaliCounterexampleCenters_inter_eq_empty] at hne
  exact Set.not_nonempty_empty hne

/-- Negation of the universal Vitali $5r$ covering statement over compact metric spaces when
pairwise disjointness $I(i) \cap I(j) = \emptyset$ is replaced by non-empty intersection
$I(i) \cap I(j) \neq \emptyset$. -/
theorem not_forall_vitali_nonempty_inter_cover_five_mul.{u, v} :
    ¬ ∀ (X : Type u) (I : Type v) [MetricSpace X] [CompactSpace X] {r : ℝ},
      0 < r → ∀ (x : I → X),
        ∃ J : Finset I,
          (∀ i ∈ J, ∀ j ∈ J, i ≠ j →
            (ballOverlapIndexSet x r i ∩ ballOverlapIndexSet x r j).Nonempty) ∧
          (⋃ i : I, Metric.ball (x i) r) ⊆ ⋃ j ∈ J, Metric.ball (x j) (5 * r) := by
  intro hall
  let X' := ULift.{u} (Set.Icc (0 : ℝ) 20)
  let I' := ULift.{v} (Fin 2)
  let x' : I' → X' := fun i ↦ ULift.up (vitaliCounterexampleCenters i.down)
  obtain ⟨J', hJ'_inter, hJ'_cov⟩ := hall X' I' one_pos x'
  refine vitali_nonempty_inter_counterexample ⟨J'.map ⟨ULift.down, ULift.down_injective⟩, ?_, ?_⟩
  · intro i hi j hj hij
    obtain ⟨i', hi', rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨j', hj', rfl⟩ := Finset.mem_map.mp hj
    have hij' : i' ≠ j' := fun h ↦ hij (congrArg ULift.down h)
    obtain ⟨k', ⟨y', hy'i, hy'k⟩, ⟨z', hz'j, hz'k⟩⟩ := hJ'_inter i' hi' j' hj' hij'
    exact ⟨k'.down, ⟨y'.down, hy'i, hy'k⟩, ⟨z'.down, hz'j, hz'k⟩⟩
  · intro y hy
    obtain ⟨i, hyi⟩ := Set.mem_iUnion.mp hy
    have hy' : ULift.up y ∈ ⋃ i' : I', Metric.ball (x' i') 1 :=
      Set.mem_iUnion.mpr ⟨ULift.up i, hyi⟩
    obtain ⟨j', hj'J, hyj'⟩ := Set.mem_iUnion₂.mp (hJ'_cov hy')
    exact Set.mem_iUnion₂.mpr ⟨j'.down, Finset.mem_map.mpr ⟨j', hj'J, rfl⟩, hyj'⟩

end Counterexample

end Papers.arxiv_2303_10132
