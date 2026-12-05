module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julián C. Cano, Carlos A. Di Prisco,
   "Topological games in Ramsey spaces", arXiv:2305.09611 (v2),
   https://arxiv.org/abs/2305.09611v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.Basic
public import PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.Ellentuck
public import PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.StrictFinitization
public import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Ultrametric, Completeness, and Non-Ramsey Subsets of Topological Ramsey Spaces

Formalization of the Section 3 results of Cano and Di Prisco, "Topological games in Ramsey spaces"
(`arXiv:2305.09611v2`, `Topological_games_in_Ramsey_spaces__final_version_.tex`), built on the
canonical `Descriptive.TopologicalRamseySpace` interface:

- Combinatorial structures `(R, ≤, approx)`, Ramsey and Ramsey-null subsets (Definition 3.1),
  Todorčević's topological Ramsey spaces (Definition 3.2,
  `CombinatorialStructure.IsTopologicalRamseySpace`), the connection to axiomatized topological
  Ramsey spaces (Definition 3.3, `Descriptive.TopologicalRamseySpace` + `HasStrictFinitization`,
  `isTopologicalRamseySpace_of_axiomatized`), and an explicit non-axiomatized witness
  (`exists_nonAxiomatized_todorcevicTopologicalRamseySpace`).
- The explicit complete ultrametric `trsDist` ($\rho(A, B) = 1 / 2^k$ where $k$ is the least
  index with $r_k(A) \neq r_k(B)$) compatible with the metric topology on `R` (`trsMetricSpace`,
  `isUltrametricDist_trs`, `completeSpace_trs`).
- The characterization of the direct image `approxImage n a B` and approximation restriction
  `approxRestrict a B` (`approxImage_eq_setOf_initSeg_depth_lt_top`).
- Topological Ramsey spaces without isolated points (`HasNoIsolatedPoints`, equivalence with
  non-openness of singletons in `ellentuckTopology R`, sufficiency of infinite one-step
  approximation images `hasNoIsolatedPoints_of_forall_approxImage_infinite`, and verification
  for the Ellentuck space `hasNoIsolatedPoints_infSubNat`).
- Todorčević's axiom-of-choice construction of a subset that is not completely Ramsey in every
  topological Ramsey space without isolated points (`exists_cantor_embedding_matSet`,
  `exists_not_isCompletelyRamsey_of_noIsolatedPoints`), proved under standard Lean axioms.
- General fusion sequences and unique fusion limits (Definition 3.4,
  `fusion_limit_existsUnique`) and Todorčević's Abstract Ellentuck Theorem (Theorem 3.5,
  `abstract_ellentuck_theorem_part1`, `abstract_ellentuck_theorem_part2`,
  `abstract_ellentuck_theorem_part3`).
-/

namespace Papers.arxiv_2305_09611.Descriptive.TopologicalRamseySpace
export PaperLib.SetTheory.Ramsey.TopologicalRamseySpace (
  nonempty_space approx surj_approx matSet mem_matSet_iff matSet_mono_right
  ellentuckBasis mem_ellentuckBasis_iff ellentuckTopology ellentuckTopology_def
  IsCompletelyRamsey IsRamseyNull)
end Papers.arxiv_2305_09611.Descriptive.TopologicalRamseySpace

public section

namespace Papers.arxiv_2305_09611

open _root_.Descriptive PaperLib.SetTheory.Ramsey PaperLib.SetTheory.Ramsey.TopologicalRamseySpace
  Filter Topology

universe u v

/-! ### Explicit complete ultrametric on a topological Ramsey space -/

section UltrametricDist

variable {R : Type u} {AR : Type v} [Preorder R] [TopologicalSpace R] [Preorder AR]
  [TopologicalRamseySpace R AR]

/-- The canonical ultrametric distance on a topological Ramsey space `R`: `trsDist A B = 1 / 2 ^ k`
where `k` is the least `n : ℕ` with `approx n A ≠ approx n B`, and `0` when `A = B`. -/
noncomputable def trsDist (A B : R) : ℝ := by
  classical
  exact if h : ∃ n : ℕ, approx n A ≠ approx n B then (1 : ℝ) / (2 : ℝ) ^ (Nat.find h) else 0

/-- Definitional equation for `trsDist`. -/
lemma trsDist_def (A B : R) :
    trsDist A B =
      (by
        classical
        exact if h : ∃ n : ℕ, approx n A ≠ approx n B then
          (1 : ℝ) / (2 : ℝ) ^ (Nat.find h) else 0) := by
  rfl

/-- The ultrametric distance from a point to itself is zero. -/
@[simp]
theorem trsDist_self (A : R) : trsDist A A = 0 := by
  classical
  rw [trsDist_def]
  split_ifs with h
  · exact (h.choose_spec rfl).elim
  · rfl

/-- If `k` is the least index where `approx k A ≠ approx k B`, then `trsDist A B = 1 / 2 ^ k`. -/
theorem trsDist_eq_inv_pow {A B : R} {k : ℕ} (hk : approx k A ≠ approx k B)
    (hmin : ∀ j < k, approx j A = approx j B) :
    trsDist A B = 1 / (2 : ℝ) ^ k := by
  classical
  rw [trsDist_def]
  have hex : ∃ n : ℕ, approx n A ≠ approx n B := ⟨k, hk⟩
  split_ifs
  have hfind : Nat.find hex = k :=
    le_antisymm (Nat.find_min' hex hk) (not_lt.mp fun hlt ↦ Nat.find_spec hex (hmin _ hlt))
  rw [hfind]

/-- For distinct elements `A ≠ B`, `trsDist A B = 1 / 2 ^ k` for the minimal `k` separating their
approximations. -/
theorem trsDist_eq_of_ne {A B : R} (hAB : A ≠ B) :
    ∃ k : ℕ, approx k A ≠ approx k B ∧ (∀ j < k, approx j A = approx j B) ∧
      trsDist A B = 1 / (2 : ℝ) ^ k := by
  classical
  have hex : ∃ n : ℕ, approx n A ≠ approx n B := by
    by_contra h; push Not at h; exact hAB (eq_of_forall_approx_eq h)
  have hmin : ∀ j < Nat.find hex, approx j A = approx j B :=
    fun j hj ↦ by by_contra hne; exact Nat.find_min hex hj hne
  exact ⟨Nat.find hex, Nat.find_spec hex, hmin, trsDist_eq_inv_pow (Nat.find_spec hex) hmin⟩

/-- The ultrametric distance is nonnegative. -/
theorem trsDist_nonneg (A B : R) : 0 ≤ trsDist A B := by
  by_cases hAB : A = B
  · subst hAB; simp
  · obtain ⟨k, _, _, hk⟩ := trsDist_eq_of_ne hAB
    rw [hk]; positivity

/-- The ultrametric distance is symmetric. -/
theorem trsDist_symm (A B : R) : trsDist A B = trsDist B A := by
  by_cases hAB : A = B
  · subst hAB; rfl
  · obtain ⟨k, hk, hmin, hdist⟩ := trsDist_eq_of_ne hAB
    rw [hdist, trsDist_eq_inv_pow hk.symm fun j hj ↦ (hmin j hj).symm]

/-- The ultrametric distance vanishes if and only if the two points are equal. -/
theorem trsDist_eq_zero {A B : R} : trsDist A B = 0 ↔ A = B := by
  refine ⟨fun h ↦ by_contra fun hAB ↦ ?_, fun h ↦ h ▸ trsDist_self A⟩
  obtain ⟨k, _, _, hk⟩ := trsDist_eq_of_ne hAB
  have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ k := by positivity
  linarith

private lemma inv_two_pow_le_trsDist_of_approx_ne {A B : R} {k : ℕ}
    (hk : approx k A ≠ approx k B) : (1 : ℝ) / (2 : ℝ) ^ k ≤ trsDist A B := by
  have hAB : A ≠ B := fun h ↦ hk (congrArg (approx k) h)
  obtain ⟨m, _, hmin, hdist⟩ := trsDist_eq_of_ne hAB
  have hmk : m ≤ k := not_lt.mp fun hlt ↦ hk (hmin k hlt)
  rw [hdist]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hmk)

/-- Strong triangle (ultrametric) inequality for `trsDist`. -/
theorem trsDist_le_max (A B C : R) : trsDist A C ≤ max (trsDist A B) (trsDist B C) := by
  by_cases hAC : A = C
  · subst hAC; rw [trsDist_self]; exact le_trans (trsDist_nonneg A B) (le_max_left _ _)
  · obtain ⟨k, hk, _, hdistAC⟩ := trsDist_eq_of_ne hAC
    rw [hdistAC]
    by_cases hAB : approx k A = approx k B
    · exact le_trans (inv_two_pow_le_trsDist_of_approx_ne fun h ↦ hk (hAB.trans h))
        (le_max_right _ _)
    · exact le_trans (inv_two_pow_le_trsDist_of_approx_ne hAB) (le_max_left _ _)

/-- Triangle inequality for `trsDist`. -/
theorem trsDist_triangle (A B C : R) : trsDist A C ≤ trsDist A B + trsDist B C :=
  le_trans (trsDist_le_max A B C)
    (max_le (le_add_of_nonneg_right (trsDist_nonneg B C))
      (le_add_of_nonneg_left (trsDist_nonneg A B)))

/-- Open balls of radius `1 / 2 ^ n` coincide exactly with `n`-th approximation cylinders. -/
theorem trsDist_lt_inv_pow_iff {A B : R} {n : ℕ} :
    trsDist A B < 1 / (2 : ℝ) ^ n ↔ approx n A = approx n B := by
  constructor
  · intro hlt
    by_contra hne
    linarith [inv_two_pow_le_trsDist_of_approx_ne hne]
  · intro heq
    by_cases hAB : A = B
    · subst hAB; rw [trsDist_self]; positivity
    · obtain ⟨k, hk, _, hdist⟩ := trsDist_eq_of_ne hAB
      have hnk : n < k := by
        by_contra hle; exact hk (approx_eq_of_approx_eq_of_le heq (not_lt.mp hle))
      rw [hdist]
      exact one_div_lt_one_div_of_lt (by positivity)
        (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hnk)

end UltrametricDist

@[instance_reducible]
private noncomputable def trsMetricSpaceRaw (R : Type u) [Preorder R] [TopologicalSpace R]
    {AR : Type v} [Preorder AR] [TopologicalRamseySpace R AR] : MetricSpace R :=
  { dist := trsDist
    dist_self := trsDist_self
    dist_comm := trsDist_symm
    dist_triangle := trsDist_triangle
    eq_of_dist_eq_zero := fun h ↦ trsDist_eq_zero.mp h }

private lemma exists_inv_two_pow_le {ε : ℝ} (hε : 0 < ε) : ∃ n : ℕ, 1 / (2 : ℝ) ^ n ≤ ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  exact ⟨n, by have hEq : (1 / 2 : ℝ) ^ n = 1 / (2 : ℝ) ^ n := by rw [one_div, inv_pow, one_div]
               linarith⟩

private lemma top_eq_trsMetricSpaceRaw {R : Type u} {AR : Type v} [Preorder R] [TopologicalSpace R]
    [Preorder AR] [TopologicalRamseySpace R AR] :
    ‹TopologicalSpace R› =
      (trsMetricSpaceRaw R).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
  refine TopologicalSpace.ext_iff.mpr fun U ↦ ?_
  rw [isOpen_iff_approx]
  let _ : MetricSpace R := trsMetricSpaceRaw R
  rw [Metric.isOpen_iff]
  constructor
  · intro hU A hA
    obtain ⟨n, hn⟩ := hU A hA
    exact ⟨1 / (2 : ℝ) ^ n, by positivity,
      fun B hB ↦ hn (trsDist_lt_inv_pow_iff.mp (Metric.mem_ball.mp hB))⟩
  · intro hU A hA
    obtain ⟨ε, hε, hball⟩ := hU A hA
    obtain ⟨n, hn⟩ := exists_inv_two_pow_le hε
    exact ⟨n, fun B hB ↦ hball (Metric.mem_ball.mpr
      (lt_of_lt_of_le (trsDist_lt_inv_pow_iff.mpr hB) hn))⟩

/-- The explicit complete ultrametric `MetricSpace` structure on any topological Ramsey space `R`,
whose induced topology agrees definitionally with `[TopologicalSpace R]`. -/
@[instance_reducible]
noncomputable def trsMetricSpace (R : Type u) [Preorder R] [TopologicalSpace R] {AR : Type v}
    [Preorder AR] [TopologicalRamseySpace R AR] : MetricSpace R :=
  (trsMetricSpaceRaw R).replaceTopology top_eq_trsMetricSpaceRaw

section UltrametricSpace

variable {R : Type u} {AR : Type v} [Preorder R] [TopologicalSpace R] [Preorder AR]
  [TopologicalRamseySpace R AR]

/-- The distance of `trsMetricSpace R` is `trsDist`. -/
@[simp]
theorem dist_trsMetricSpace (A B : R) :
    @dist R (trsMetricSpace R).toDist A B = trsDist A B := by
  rfl

/-- The open ball of radius `1 / 2 ^ n` around `A` in `trsMetricSpace R` is the cylinder
`{B : R | approx n B = approx n A}`. -/
theorem ball_trsMetricSpace_inv_pow (A : R) (n : ℕ) :
    @Metric.ball R (trsMetricSpace R).toPseudoMetricSpace A (1 / (2 : ℝ) ^ n) =
      {B : R | approx n B = approx n A} := by
  ext B; exact trsDist_lt_inv_pow_iff

/-- `trsMetricSpace R` is an ultrametric space. -/
theorem isUltrametricDist_trs : @IsUltrametricDist R (trsMetricSpace R).toDist :=
  @IsUltrametricDist.mk R (trsMetricSpace R).toDist trsDist_le_max

/-- Every topological Ramsey space is complete under the ultrametric `trsMetricSpace R`. -/
theorem completeSpace_trs : @CompleteSpace R (trsMetricSpace R).toUniformSpace := by
  let _ : MetricSpace R := trsMetricSpace R
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hstab : ∀ n : ℕ, ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, approx n (u i) = approx n (u j) := fun n ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (1 / (2 : ℝ) ^ n) (by positivity)
    exact ⟨N, fun i hi j hj ↦ trsDist_lt_inv_pow_iff.mp (hN i hi j hj)⟩
  choose N hN using hstab
  have hprefix : ∀ n : ℕ, ∃ A : R, ∀ i ≤ n, approx i A = approx i (u (N i)) := fun n ↦
    ⟨u ((Finset.range (n + 1)).sup N), fun i hi ↦
      hN i _ (Finset.le_sup (f := N) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))) (N i) le_rfl⟩
  obtain ⟨L, hL⟩ := closed_in_baire (fun n ↦ approx n (u (N n))) hprefix
  refine ⟨L, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_inv_two_pow_le hε
  exact ⟨N n, fun i hi ↦ lt_of_lt_of_le (trsDist_lt_inv_pow_iff.mpr
    ((hN n i hi (N n) le_rfl).trans (hL n).symm)) hn⟩

end UltrametricSpace

/-! ### Approximation restriction and direct image characterization -/

section ApproxRestriction

variable {R : Type u} {AR : Type v} [Preorder R] [TopologicalSpace R] [Preorder AR]
  [TopologicalRamseySpace R AR]

/-- The restriction `AR ↾ [a, B] = {b : AR | a ⊑ b ∧ depth B b < ⊤}` of finite approximations
to a basic Ellentuck set `[a, B]`. -/
def approxRestrict (a : AR) (B : R) : Set AR :=
  {b : AR | IsInitSegAR R a b ∧ depth B b < ⊤}

/-- Definitional equation for `approxRestrict`. -/
lemma approxRestrict_def (a : AR) (B : R) :
    approxRestrict a B = {b : AR | IsInitSegAR R a b ∧ depth B b < ⊤} := by
  rfl

/-- Membership characterization for `approxRestrict`. -/
@[simp, grind =]
lemma mem_approxRestrict_iff {a b : AR} {B : R} :
    b ∈ approxRestrict a B ↔ IsInitSegAR R a b ∧ depth B b < ⊤ :=
  Iff.rfl

/-- Characterization of the `n`-th direct image `approxImage n a B` (`r_n '' [a, B]`) for
`lengthAR R a ≤ n`: it equals `{d : AR | lengthAR R d = n ∧ IsInitSegAR R a d ∧ depth B d < ⊤}`.
This holds for every topological Ramsey space without requiring `HasStrictFinitization`. -/
theorem approxImage_eq_setOf_initSeg_depth_lt_top {n : ℕ} {a : AR} {B : R}
    (hn : lengthAR R a ≤ n) :
    approxImage n a B =
      {d : AR | lengthAR R d = n ∧ IsInitSegAR R a d ∧ depth B d < ⊤} := by
  ext d
  simp only [mem_approxImage_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨D, hD, rfl⟩
    obtain ⟨hDB, hDa⟩ := mem_matSet_iff_le_and_approx_lengthAR.mp hD
    exact ⟨lengthAR_approx n D, isInitSegAR_iff.mpr ⟨lengthAR R a, n, D, hn, hDa, rfl⟩,
      depth_lt_top_iff_matSet_nonempty.mpr ⟨D, mem_matSet_iff.mpr ⟨hDB, n, rfl⟩⟩⟩
  · rintro ⟨hdlen, had, hdepth⟩
    obtain ⟨D, hD⟩ := depth_lt_top_iff_matSet_nonempty.mp hdepth
    exact ⟨D, matSet_subset_matSet_of_isInitSegAR had le_rfl hD,
      hdlen ▸ (mem_matSet_iff_le_and_approx_lengthAR.mp hD).2⟩

/-- The `n`-th direct image `approxImage n a B` is the slice of `approxRestrict a B` at length `n`
for every `n ≥ lengthAR R a`. -/
theorem approxImage_eq_approxRestrict_inter {n : ℕ} {a : AR} {B : R} (hn : lengthAR R a ≤ n) :
    approxImage n a B = {d ∈ approxRestrict a B | lengthAR R d = n} := by
  rw [approxImage_eq_setOf_initSeg_depth_lt_top hn]
  ext d; simp only [Set.mem_ofPred_eq, mem_approxRestrict_iff]; tauto

/-- The restriction `approxRestrict a B` is the union of `approxImage n a B` over all
`n ≥ lengthAR R a`. -/
theorem iUnion_approxImage_eq_approxRestrict (a : AR) (B : R) :
    (⋃ (n : ℕ) (_ : lengthAR R a ≤ n), approxImage n a B) = approxRestrict a B := by
  ext d
  simp only [Set.mem_iUnion, mem_approxRestrict_iff]
  constructor
  · rintro ⟨n, hn, hd⟩
    rw [approxImage_eq_setOf_initSeg_depth_lt_top hn] at hd
    exact ⟨hd.2.1, hd.2.2⟩
  · rintro ⟨had, hdepth⟩
    exact ⟨lengthAR R d, had.lengthAR_le,
      (approxImage_eq_setOf_initSeg_depth_lt_top had.lengthAR_le).symm ▸ ⟨rfl, had, hdepth⟩⟩

end ApproxRestriction

/-! ### Spaces without isolated points -/

section NoIsolatedPoints

/-- A topological Ramsey space `R` has **no isolated points** if every nonempty basic Ellentuck
open set `matSet a B` is infinite. -/
def HasNoIsolatedPoints (R : Type u) [Preorder R] [TopologicalSpace R] {AR : Type v}
    [Preorder AR] [TopologicalRamseySpace R AR] : Prop :=
  ∀ (a : AR) (B : R), (matSet a B).Nonempty → (matSet a B).Infinite

/-- Definitional equation for `HasNoIsolatedPoints`. -/
lemma hasNoIsolatedPoints_def (R : Type u) [Preorder R] [TopologicalSpace R] {AR : Type v}
    [Preorder AR] [TopologicalRamseySpace R AR] :
    HasNoIsolatedPoints R =
      (∀ (a : AR) (B : R), (matSet a B).Nonempty → (matSet a B).Infinite) := by
  rfl

variable {R : Type u} {AR : Type v} [Preorder R] [TopologicalSpace R] [Preorder AR]
  [TopologicalRamseySpace R AR]

/-- Characterization of `HasNoIsolatedPoints`. -/
@[simp]
lemma hasNoIsolatedPoints_iff :
    HasNoIsolatedPoints R ↔ ∀ (a : AR) (B : R), (matSet a B).Nonempty → (matSet a B).Infinite :=
  Iff.rfl

/-- A topological Ramsey space has no isolated points if and only if no singleton `{A}` is open in
the Ellentuck topology `ellentuckTopology R`. -/
theorem hasNoIsolatedPoints_iff_not_isOpen_singleton :
    HasNoIsolatedPoints R ↔ ∀ A : R, ¬ @IsOpen R (ellentuckTopology R) {A} := by
  constructor
  · intro hno A hopen
    have hnhds : ({A} : Set R) ∈ @nhds R (ellentuckTopology R) A := by
      let _ : TopologicalSpace R := ellentuckTopology R; exact hopen.mem_nhds rfl
    obtain ⟨a, B, hA, hsub⟩ := mem_nhds_ellentuckTopology_iff.mp hnhds
    exact hno a B ⟨A, hA⟩ ((Set.finite_singleton A).subset hsub)
  · intro hno a B ⟨A, hA⟩ hfin
    have hT2 : @T2Space R (ellentuckTopology R) :=
      @T2Space.mk R (ellentuckTopology R) fun X Y h ↦ by
        obtain ⟨U, V, hU, hV, hXU, hYV, hd⟩ := t2_separation h
        exact ⟨U, V, ellentuckTopology_le_instTopologicalSpace U hU,
          ellentuckTopology_le_instTopologicalSpace V hV, hXU, hYV, hd⟩
    have hT1 : @T1Space R (ellentuckTopology R) := @T2Space.t1Space R (ellentuckTopology R) hT2
    have hclosed : @IsClosed R (ellentuckTopology R) (matSet a B \ {A}) :=
      @Set.Finite.isClosed R (ellentuckTopology R) hT1 _ hfin.sdiff
    have hEq : ({A} : Set R) = matSet a B ∩ (matSet a B \ {A})ᶜ := by
      ext X
      simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]
      exact ⟨fun h ↦ ⟨h ▸ hA, fun ⟨_, hne⟩ ↦ hne h⟩,
        fun ⟨hX, hnot⟩ ↦ by_contra fun hne ↦ hnot ⟨hX, hne⟩⟩
    exact hno A (hEq ▸ @IsOpen.inter R (ellentuckTopology R) _ _
      (isOpen_ellentuckTopology_matSet a B)
      (@IsClosed.isOpen_compl R (ellentuckTopology R) _ hclosed))

/-- If `approxImage (lengthAR R a + 1) a B` is infinite for every nonempty basic Ellentuck set
`matSet a B`, then `R` has no isolated points. -/
theorem hasNoIsolatedPoints_of_forall_approxImage_infinite
    (h : ∀ (a : AR) (B : R), (matSet a B).Nonempty →
      (approxImage (lengthAR R a + 1) a B).Infinite) :
    HasNoIsolatedPoints R := by
  intro a B hne hfin
  have hEq : approxImage (lengthAR R a + 1) a B = (approx (lengthAR R a + 1)) '' matSet a B := by
    ext d; simp only [mem_approxImage_iff, Set.mem_image]
  exact h a B hne (hEq ▸ hfin.image _)

/-- The canonical Ellentuck space `InfSubNat` has no isolated points. -/
theorem hasNoIsolatedPoints_infSubNat : HasNoIsolatedPoints InfSubNat := by
  intro s A ⟨X, hX⟩
  rw [matSet_infSubNat_eq] at hX
  obtain ⟨hseg, hXA⟩ := hX
  have hne_eq : (s : Set ℕ) ≠ (X : Set ℕ) := fun heq ↦ X.infinite (heq ▸ s.finite_toSet)
  obtain ⟨k, hkX, hsk⟩ := (isNatInitialSegment_iff.mp hseg).resolve_left hne_eq
  let rest : Set ℕ := (X : Set ℕ) \ insert k (s : Set ℕ)
  let drop : ℕ → InfSubNat :=
    fun n ↦ ⟨(X : Set ℕ) \ {n}, X.infinite.sdiff (Set.finite_singleton n)⟩
  have hdrop_mem : ∀ n ∈ rest, drop n ∈ matSet s A := fun n hn ↦ by
    rw [matSet_infSubNat_eq]
    refine ⟨isNatInitialSegment_iff.mpr (Or.inr ⟨k,
      ⟨hkX, fun hnk ↦ hn.2 (hnk ▸ Set.mem_insert _ _)⟩, ?_⟩), Set.sdiff_subset.trans hXA⟩
    ext m
    simp only [Set.mem_ofPred_eq, drop]
    refine ⟨fun hms ↦ ?_, fun ⟨⟨hmX, _⟩, hmk⟩ ↦ by simpa [hsk] using ⟨hmX, hmk⟩⟩
    have hmX : m ∈ (X : Set ℕ) ∧ m < k := by simpa [hsk] using hms
    exact ⟨⟨hmX.1, fun hmn ↦ hn.2 (Set.mem_insert_of_mem k (hmn ▸ hms))⟩, hmX.2⟩
  have hdrop_inj : Set.InjOn drop rest := fun n₁ hn₁ n₂ _ hEq ↦ by
    have hcar : (X : Set ℕ) \ {n₁} = (X : Set ℕ) \ {n₂} :=
      congrArg (fun Y : InfSubNat ↦ (Y : Set ℕ)) hEq
    by_contra hne'
    have hmem : n₁ ∈ (X : Set ℕ) \ {n₂} := ⟨hn₁.1, hne'⟩
    rw [← hcar] at hmem
    exact hmem.2 rfl
  exact ((X.infinite.sdiff (s.finite_toSet.insert k)).image hdrop_inj).mono
    (Set.image_subset_iff.mpr hdrop_mem)

end NoIsolatedPoints

/-! ### Cantor embeddings and AC construction of a non-completely-Ramsey subset -/

private structure CantorNode (R : Type u) [Preorder R] [TopologicalSpace R] {AR : Type v}
    [Preorder AR] [TopologicalRamseySpace R AR] (B : R) where
  val : AR
  nonempty : (matSet val B).Nonempty

section NonRamseyAC

variable {R : Type u} {AR : Type v} [Preorder R] [TopologicalSpace R] [Preorder AR]
  [TopologicalRamseySpace R AR]

private lemma exists_split_approx (hno : HasNoIsolatedPoints R) {c : AR} {B : R}
    (hc : (matSet c B).Nonempty) :
    ∃ (c₀ c₁ : AR), c₀ ≠ c₁ ∧ lengthAR R c₀ = lengthAR R c₁ ∧ lengthAR R c < lengthAR R c₀ ∧
      IsInitSegAR R c c₀ ∧ IsInitSegAR R c c₁ ∧
      (matSet c₀ B).Nonempty ∧ (matSet c₁ B).Nonempty := by
  obtain ⟨X₀, hX₀, X₁, hX₁, hne⟩ := (hno c B hc).nontrivial
  have hex : ∃ n : ℕ, approx n X₀ ≠ approx n X₁ := by
    by_contra h; push Not at h; exact hne (eq_of_forall_approx_eq h)
  obtain ⟨n, hn⟩ := hex
  obtain ⟨hX₀le, hX₀c⟩ := mem_matSet_iff_le_and_approx_lengthAR.mp hX₀
  obtain ⟨hX₁le, hX₁c⟩ := mem_matSet_iff_le_and_approx_lengthAR.mp hX₁
  have hlt : lengthAR R c < n := by
    by_contra hle
    exact hn (approx_eq_of_approx_eq_of_le (hX₀c.trans hX₁c.symm) (not_lt.mp hle))
  exact ⟨approx n X₀, approx n X₁, hn, by rw [lengthAR_approx, lengthAR_approx],
    by rw [lengthAR_approx]; exact hlt,
    isInitSegAR_iff.mpr ⟨lengthAR R c, n, X₀, hlt.le, hX₀c, rfl⟩,
    isInitSegAR_iff.mpr ⟨lengthAR R c, n, X₁, hlt.le, hX₁c, rfl⟩,
    ⟨X₀, mem_matSet_iff.mpr ⟨hX₀le, n, rfl⟩⟩,
    ⟨X₁, mem_matSet_iff.mpr ⟨hX₁le, n, rfl⟩⟩⟩

private noncomputable def splitNode (hno : HasNoIsolatedPoints R) (B : R)
    (u : CantorNode R B) : CantorNode R B × CantorNode R B :=
  let h := exists_split_approx hno u.nonempty
  let c₀ := Classical.choose h
  let h₁ := Classical.choose_spec h
  let c₁ := Classical.choose h₁
  let h₂ := Classical.choose_spec h₁
  (⟨c₀, h₂.2.2.2.2.2.1⟩, ⟨c₁, h₂.2.2.2.2.2.2⟩)

private lemma splitNode_spec (hno : HasNoIsolatedPoints R) (B : R) (u : CantorNode R B) :
    let p := splitNode hno B u
    p.1.val ≠ p.2.val ∧ lengthAR R p.1.val = lengthAR R p.2.val ∧
    lengthAR R u.val < lengthAR R p.1.val ∧
    IsInitSegAR R u.val p.1.val ∧ IsInitSegAR R u.val p.2.val := by
  dsimp only [splitNode]
  set h := exists_split_approx hno u.nonempty
  set h₂ := Classical.choose_spec (Classical.choose_spec h)
  exact ⟨h₂.1, h₂.2.1, h₂.2.2.1, h₂.2.2.2.1, h₂.2.2.2.2.1⟩

private noncomputable def cantorTree (hno : HasNoIsolatedPoints R) {a : AR} {B : R}
    (hne : (matSet a B).Nonempty) : List Bool → CantorNode R B
  | [] => ⟨a, hne⟩
  | b :: s => let p := splitNode hno B (cantorTree hno hne s); if b then p.2 else p.1

private def prefixRev (x : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | k + 1 => x k :: prefixRev x k

private lemma prefixRev_eq_of_forall_lt {x y : ℕ → Bool} {k : ℕ}
    (h : ∀ j < k, x j = y j) : prefixRev x k = prefixRev y k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [prefixRev]
    rw [h k (Nat.lt_succ_self k), ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj)]

/-- In any topological Ramsey space without isolated points, every nonempty basic Ellentuck set
`matSet a B` admits a Cantor embedding `(ℕ → Bool) ↪ matSet a B`. -/
theorem exists_cantor_embedding_matSet (hno : HasNoIsolatedPoints R) {a : AR} {B : R}
    (hne : (matSet a B).Nonempty) :
    ∃ f : (ℕ → Bool) → R, Function.Injective f ∧ ∀ x : ℕ → Bool, f x ∈ matSet a B := by
  let node : (ℕ → Bool) → ℕ → CantorNode R B := fun x k ↦ cantorTree hno hne (prefixRev x k)
  let approxAt : (ℕ → Bool) → ℕ → AR := fun x k ↦ (node x k).val
  let lenAt : (ℕ → Bool) → ℕ → ℕ := fun x k ↦ lengthAR R (approxAt x k)
  have hstep : ∀ x k, IsInitSegAR R (approxAt x k) (approxAt x (k + 1)) ∧
      lenAt x k < lenAt x (k + 1) := fun x k ↦ by
    have hsp := splitNode_spec hno B (node x k)
    change IsInitSegAR R (node x k).val
      (if x k then (splitNode hno B (node x k)).2 else (splitNode hno B (node x k)).1).val ∧
      lengthAR R (node x k).val < lengthAR R
        (if x k then (splitNode hno B (node x k)).2 else (splitNode hno B (node x k)).1).val
    cases x k
    · simpa using ⟨hsp.2.2.2.1, hsp.2.2.1⟩
    · simpa [← hsp.2.1] using ⟨hsp.2.2.2.2, hsp.2.2.1⟩
  have hle_len : ∀ x k, k ≤ lenAt x k :=
    fun x k ↦ (strictMono_nat_of_lt_succ fun n ↦ (hstep x n).2).id_le k
  have hinit_le : ∀ x {k m}, k ≤ m → IsInitSegAR R (approxAt x k) (approxAt x m) := by
    intro x k m hkm
    induction m with
    | zero => obtain rfl := Nat.le_zero.mp hkm; exact isInitSegAR_refl R _
    | succ m ih =>
      rcases hkm.eq_or_lt with rfl | hlt
      · exact isInitSegAR_refl R _
      · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (hstep x m).1
  let wit : (ℕ → Bool) → ℕ → R := fun x k ↦ Classical.choose (node x k).nonempty
  have hwit_mem : ∀ x k, wit x k ∈ matSet (approxAt x k) B :=
    fun x k ↦ Classical.choose_spec (node x k).nonempty
  have hwit_agree : ∀ x {k m i}, k ≤ m → i ≤ lenAt x k →
      approx i (wit x m) = approx i (wit x k) := by
    intro x k m i hkm hi
    have hmk := (mem_matSet_iff_le_and_approx_lengthAR.mp (hwit_mem x m)).2
    have hkk := (mem_matSet_iff_le_and_approx_lengthAR.mp (hwit_mem x k)).2
    exact approx_eq_of_approx_eq_of_le
      (((isInitSegAR_iff_forall.mp (hinit_le x hkm)).2 (wit x m) hmk).trans hkk.symm) hi
  have hex_lim : ∀ x : ℕ → Bool, ∃ L : R, ∀ i : ℕ, approx i L = approx i (wit x i) := fun x ↦
    closed_in_baire (fun i ↦ approx i (wit x i))
      fun m ↦ ⟨wit x m, fun i hi ↦ hwit_agree x hi (hle_len x i)⟩
  choose f hf using hex_lim
  have hf_node : ∀ x k, approx (lenAt x k) (f x) = approxAt x k := fun x k ↦ by
    rw [hf x (lenAt x k), hwit_agree x (hle_len x k) le_rfl]
    exact (mem_matSet_iff_le_and_approx_lengthAR.mp (hwit_mem x k)).2
  refine ⟨f, ?_, fun x ↦ mem_matSet_iff_le_and_approx_lengthAR.mpr ⟨?_, hf_node x 0⟩⟩
  · intro x y hxy
    by_contra hne_xy
    have hex : ∃ k : ℕ, x k ≠ y k := by
      by_contra h; push Not at h; exact hne_xy (funext h)
    classical
    let k : ℕ := Nat.find hex
    have hk_ne : x k ≠ y k := Nat.find_spec hex
    have hk_pre : prefixRev x k = prefixRev y k := prefixRev_eq_of_forall_lt fun j hj ↦ by
      by_contra hne'; exact Nat.find_min hex hj hne'
    have hsp := splitNode_spec hno B (node x k)
    have hsplit : lenAt x (k + 1) = lenAt y (k + 1) ∧ approxAt x (k + 1) ≠ approxAt y (k + 1) := by
      change lengthAR R (cantorTree hno hne (x k :: prefixRev x k)).val =
        lengthAR R (cantorTree hno hne (y k :: prefixRev y k)).val ∧
        (cantorTree hno hne (x k :: prefixRev x k)).val ≠
          (cantorTree hno hne (y k :: prefixRev y k)).val
      rw [← hk_pre]
      simp only [cantorTree]
      cases hx : x k <;> cases hy : y k
      · exact (hk_ne (hx.trans hy.symm)).elim
      · exact ⟨hsp.2.1, hsp.1⟩
      · exact ⟨hsp.2.1.symm, hsp.1.symm⟩
      · exact (hk_ne (hx.trans hy.symm)).elim
    exact hsplit.2 (by rw [← hf_node x (k + 1), ← hf_node y (k + 1), hsplit.1, hxy])
  · rw [le_iff_forall_exists_approx_le]
    intro i
    rw [hf x i]
    exact le_iff_forall_exists_approx_le.mp
      (mem_matSet_iff_le_and_approx_lengthAR.mp (hwit_mem x i)).1 i

/-- In any topological Ramsey space without isolated points, every cone `cone B` admits a Cantor
embedding `(ℕ → Bool) ↪ cone B`. -/
theorem exists_cantor_embedding_cone (hno : HasNoIsolatedPoints R) (B : R) :
    ∃ f : (ℕ → Bool) → R, Function.Injective f ∧ ∀ x : ℕ → Bool, f x ∈ cone B := by
  obtain ⟨f, hinj, hmem⟩ :=
    exists_cantor_embedding_matSet hno ((approxSet_def 0 B) ▸ approxSet_nonempty 0 B)
  exact ⟨f, hinj, fun x ↦ matSet_subset_cone (approx 0 B) B (hmem x)⟩

omit [Preorder R] [TopologicalSpace R] in
private lemma exists_two_outside_of_card_lt {α : Ordinal.{0}}
    (hα : α < Cardinal.continuum.ord)
    {ι : (ℕ → Bool) → R} (hι : Function.Injective ι)
    (prev : Set.Iio α → R × R) :
    ∃ x y : ℕ → Bool, x ≠ y ∧
      (∀ β : Set.Iio α, ι x ≠ (prev β).1 ∧ ι x ≠ (prev β).2) ∧
      (∀ β : Set.Iio α, ι y ≠ (prev β).1 ∧ ι y ≠ (prev β).2) := by
  classical
  let T : Set (ℕ → Bool) :=
    {x : ℕ → Bool | ∃ β : Set.Iio α, ι x = (prev β).1 ∨ ι x = (prev β).2}
  let g : T → Set.Iio α ⊕ Set.Iio α := fun x ↦
    let β : Set.Iio α := Classical.choose x.2
    if ι x.1 = (prev β).1 then Sum.inl β else Sum.inr β
  have hg_inj : Function.Injective g := fun x₁ x₂ hEq ↦ by
    dsimp only [g] at hEq
    set β₁ : Set.Iio α := Classical.choose x₁.2
    have hor₁ : ι x₁.1 = (prev β₁).1 ∨ ι x₁.1 = (prev β₁).2 := Classical.choose_spec x₁.2
    set β₂ : Set.Iio α := Classical.choose x₂.2
    have hor₂ : ι x₂.1 = (prev β₂).1 ∨ ι x₂.1 = (prev β₂).2 := Classical.choose_spec x₂.2
    by_cases h₁ : ι x₁.1 = (prev β₁).1 <;> by_cases h₂ : ι x₂.1 = (prev β₂).1
    · simp only [h₁, h₂, ↓reduceIte, Sum.inl.injEq] at hEq
      rw [hEq] at h₁; exact Subtype.ext (hι (h₁.trans h₂.symm))
    · simp only [h₁, h₂, ↓reduceIte, reduceCtorEq] at hEq
    · simp only [h₁, h₂, ↓reduceIte, reduceCtorEq] at hEq
    · simp only [h₁, h₂, ↓reduceIte, Sum.inr.injEq] at hEq
      have hr₁ := hor₁.resolve_left h₁
      rw [hEq] at hr₁; exact Subtype.ext (hι (hr₁.trans (hor₂.resolve_left h₂).symm))
  have hcard_cantor : Cardinal.mk (ℕ → Bool) = Cardinal.continuum := by
    rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.lift_id, Cardinal.mk_bool, Cardinal.mk_nat,
      Cardinal.lift_id, Cardinal.two_power_aleph0]
  have exists_not_mem : ∀ S : Set (ℕ → Bool), Cardinal.mk S < Cardinal.continuum →
      ∃ z : ℕ → Bool, z ∉ S := fun S hS ↦ by
    by_contra h; push Not at h
    rw [Set.eq_univ_of_forall h, Cardinal.mk_univ, hcard_cantor] at hS
    exact lt_irrefl _ hS
  have hcard_T : Cardinal.mk T < Cardinal.continuum := by
    have hle : Cardinal.lift.{1, 0} (Cardinal.mk T) ≤ Cardinal.mk (Set.Iio α ⊕ Set.Iio α) := by
      simpa using Cardinal.lift_mk_le'.mpr ⟨⟨g, hg_inj⟩⟩
    rw [Cardinal.mk_sum, Cardinal.lift_id, Ordinal.cardinalMk_Iio, ← Cardinal.lift_add] at hle
    have hα_lt : α.card < Cardinal.continuum := Cardinal.lt_ord.mp hα
    exact Cardinal.lift_lt.mp (lt_of_le_of_lt hle (Cardinal.lift_lt.mpr
      (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hα_lt hα_lt)))
  obtain ⟨x, hx⟩ := exists_not_mem T hcard_T
  have hcard_ins : Cardinal.mk (insert x T : Set (ℕ → Bool)) < Cardinal.continuum := by
    let S₁ : Set (ℕ → Bool) := {x}
    have hle : Cardinal.mk (insert x T : Set (ℕ → Bool)) ≤ Cardinal.mk T + 1 := by
      calc Cardinal.mk ↥(S₁ ∪ T) ≤ Cardinal.mk S₁ + Cardinal.mk T := Cardinal.mk_union_le S₁ T
        _ = 1 + Cardinal.mk T := by rw [Cardinal.mk_singleton]
        _ = Cardinal.mk T + 1 := add_comm _ _
    exact lt_of_le_of_lt hle (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hcard_T
      (lt_of_lt_of_le Cardinal.one_lt_aleph0 Cardinal.aleph0_le_continuum))
  obtain ⟨y, hy⟩ := exists_not_mem (insert x T) hcard_ins
  refine ⟨x, y, fun h ↦ hy (h ▸ Set.mem_insert x T),
    fun β ↦ ⟨fun h ↦ hx ⟨β, Or.inl h⟩, fun h ↦ hx ⟨β, Or.inr h⟩⟩,
    fun β ↦ ⟨fun h ↦ hy (Set.mem_insert_of_mem x ⟨β, Or.inl h⟩),
      fun h ↦ hy (Set.mem_insert_of_mem x ⟨β, Or.inr h⟩)⟩⟩

/-- **Todorčević's AC construction of a non-completely-Ramsey subset**: in every topological Ramsey
space without isolated points, there exists a subset `X : Set R` that is not completely Ramsey. -/
theorem exists_not_isCompletelyRamsey_of_noIsolatedPoints (hno : HasNoIsolatedPoints R) :
    ∃ X : Set R, ¬ IsCompletelyRamsey X := by
  classical
  obtain ⟨A₀⟩ := nonempty_space (R := R)
  have _ : Countable (approxBelow A₀) := (countable_approxBelow A₀).to_subtype
  obtain ⟨φ, hφ_inj⟩ := Countable.exists_injective_nat (approxBelow A₀)
  let encCone : cone A₀ → (ℕ → ℕ) :=
    fun B n ↦ φ ⟨approx n B.1, approx_mem_approxBelow_of_le (mem_cone_iff.mp B.2) n⟩
  have henc_inj : Function.Injective encCone := fun B₁ B₂ hEq ↦
    Subtype.ext (eq_of_forall_approx_eq fun n ↦ congrArg Subtype.val (hφ_inj (congrFun hEq n)))
  have hcard_eq :
      Cardinal.lift.{1, 0} (Cardinal.mk (ℕ → ℕ)) =
        Cardinal.lift.{0, 1} (Cardinal.mk (Set.Iio Cardinal.continuum.ord)) := by
    have hbaire : Cardinal.mk (ℕ → ℕ) = Cardinal.continuum := by
      rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.lift_id, Cardinal.mk_nat,
        Cardinal.aleph0_power_aleph0]
    rw [hbaire, Ordinal.cardinalMk_Iio, Cardinal.card_ord, Cardinal.lift_id']
  obtain ⟨eBaire⟩ := Cardinal.lift_mk_eq.{0, 1, 0}.mp hcard_eq
  have _ : Nonempty (cone A₀) := ⟨⟨A₀, self_mem_cone A₀⟩⟩
  let enum : Set.Iio Cardinal.continuum.ord → cone A₀ := Function.invFun (eBaire ∘ encCone)
  have henum_surj : Function.Surjective enum :=
    Function.invFun_surjective (eBaire.injective.comp henc_inj)
  let step : ∀ (α : Ordinal.{0}), (∀ β : Ordinal.{0}, β < α → R × R) → R × R := fun α prev ↦
    if hα : α < Cardinal.continuum.ord then
      let hcant := exists_cantor_embedding_cone hno (enum ⟨α, hα⟩).1
      let ι := Classical.choose hcant
      let htwo := exists_two_outside_of_card_lt hα (Classical.choose_spec hcant).1
        (fun β ↦ prev β.1 β.2)
      (ι (Classical.choose htwo), ι (Classical.choose (Classical.choose_spec htwo)))
    else (A₀, A₀)
  let xy : Ordinal.{0} → R × R := WellFounded.fix wellFounded_lt step
  have hxy_spec : ∀ (α : Ordinal.{0}) (hα : α < Cardinal.continuum.ord),
      (xy α).1 ∈ cone (enum ⟨α, hα⟩).1 ∧ (xy α).2 ∈ cone (enum ⟨α, hα⟩).1 ∧
      (xy α).1 ≠ (xy α).2 ∧
      (∀ β < α, (xy α).1 ≠ (xy β).1 ∧ (xy α).1 ≠ (xy β).2) ∧
      (∀ β < α, (xy α).2 ≠ (xy β).1 ∧ (xy α).2 ≠ (xy β).2) := fun α hα ↦ by
    have hfix : xy α = step α (fun β _ ↦ xy β) := WellFounded.fix_eq wellFounded_lt step α
    rw [hfix]
    dsimp only [step]
    split_ifs
    set hcant := exists_cantor_embedding_cone hno (enum ⟨α, hα⟩).1
    have hι := Classical.choose_spec hcant
    set htwo := exists_two_outside_of_card_lt hα hι.1 (fun β : Set.Iio α ↦ xy β.1)
    have hspec₂ := Classical.choose_spec (Classical.choose_spec htwo)
    exact ⟨hι.2 _, hι.2 _, fun h ↦ hspec₂.1 (hι.1 h),
      fun β hβ ↦ hspec₂.2.1 ⟨β, hβ⟩, fun β hβ ↦ hspec₂.2.2 ⟨β, hβ⟩⟩
  let X : Set R := {z : R | ∃ (α : Ordinal.{0}) (_ : α < Cardinal.continuum.ord), z = (xy α).1}
  refine ⟨X, fun hRam ↦ ?_⟩
  obtain ⟨A, hA_le, _, hhom⟩ := isCompletelyRamsey_iff_matSet_nonempty.mp hRam
    (approx 0 A₀) A₀ (approxSet_def 0 A₀ ▸ approxSet_nonempty 0 A₀)
  have hmat_eq : matSet (approx 0 A₀) A = cone A := by
    rw [approx_zero_eq A₀ A, ← approxSet_def 0 A, approxSet_zero A]
  rw [hmat_eq] at hhom
  obtain ⟨⟨α, hα⟩, hα_eq⟩ := henum_surj ⟨A, mem_cone_iff.mpr hA_le⟩
  have hspec := hxy_spec α hα
  rw [hα_eq] at hspec
  rcases hhom with hsub | hdisj
  · obtain ⟨β, hβ, hy_eq⟩ := hsub hspec.2.1
    rcases lt_trichotomy β α with hlt | rfl | hgt
    · exact (hspec.2.2.2.2 β hlt).1 hy_eq
    · exact hspec.2.2.1 hy_eq.symm
    · exact ((hxy_spec β hβ).2.2.2.1 α hgt).2 hy_eq.symm
  · exact Set.disjoint_left.mp hdisj hspec.1 ⟨α, hα, rfl⟩

end NonRamseyAC

/-! ### Section 3 Recalls: Fusion Limits and Abstract Ellentuck Theorem -/

section AbstractEllentuckRecall

variable {R : Type u} {AR : Type v} [Preorder R] [TopologicalSpace R] [Preorder AR]
  [TopologicalRamseySpace R AR]

/-- **Fusion limit existence and uniqueness** (Definition 3.4): every general fusion sequence
`{[n k, Y k]}` admits a unique limit `Y_∞` lying in `approxSet (n k) (Y k)` for all `k`. -/
theorem fusion_limit_existsUnique {n : ℕ → ℕ} {Y : ℕ → R} (h : IsGenFusionSeq n Y) :
    ∃! L : R, ∀ k : ℕ, L ∈ approxSet (n k) (Y k) :=
  h.existsUnique_limit

/-- The singleton `{h.limit}` equals the countable intersection `⋂ k, [n k, Y k]`. -/
theorem iInter_approxSet_eq_singleton_limit {n : ℕ → ℕ} {Y : ℕ → R} (h : IsGenFusionSeq n Y) :
    (⋂ k : ℕ, approxSet (n k) (Y k)) = {h.limit} := by
  ext L
  simp only [Set.mem_iInter, Set.mem_singleton_iff]
  exact ⟨fun hL ↦ h.eq_limit_of_forall_mem hL, fun hEq k ↦ hEq ▸ h.limit_mem k⟩

/-- The singleton `{h.limit}` equals the countable cylinder intersection
`⋂ k, {X : R | approx (n k) X = approx (n k) (Y k)}`. -/
theorem iInter_cyl_eq_singleton_limit {n : ℕ → ℕ} {Y : ℕ → R} (h : IsGenFusionSeq n Y) :
    (⋂ k : ℕ, {X : R | approx (n k) X = approx (n k) (Y k)}) = {h.limit} := by
  ext L
  simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro hL
    have hn : StrictMono n := (isGenFusionSeq_iff.mp h).1
    refine eq_of_forall_approx_eq fun m ↦ ?_
    have hm1 : approx m L = approx m (Y m) :=
      approx_eq_of_approx_eq_of_le (hL m) (hn.id_le m)
    have hm2 : approx m h.limit = approx m (Y m) :=
      approx_eq_of_mem_approxSet_of_le (h.limit_mem m) (hn.id_le m)
    exact hm1.trans hm2.symm
  · rintro rfl k
    exact (mem_approxSet_iff.mp (h.limit_mem k)).2

/-- **Abstract Ellentuck Theorem, part 1** (Theorem 3.5(1)): on any topological Ramsey space,
Ramsey-null, nowhere dense, and meager sets in `ellentuckTopology R` coincide. -/
theorem abstract_ellentuck_theorem_part1 (X : Set R) :
    List.TFAE [IsRamseyNull X, @IsNowhereDense R (ellentuckTopology R) X,
      @IsMeagre R (ellentuckTopology R) X] :=
  isRamseyNull_tfae X

/-- **Abstract Ellentuck Theorem, part 2** (Theorem 3.5(2)): on any topological Ramsey space,
completely Ramsey, abstract Baire, and Baire-measurable sets in `ellentuckTopology R` coincide. -/
theorem abstract_ellentuck_theorem_part2 (X : Set R) :
    List.TFAE [IsCompletelyRamsey X, HasAbstractBaire X,
      @BaireMeasurableSet R (ellentuckTopology R) X] :=
  isCompletelyRamsey_tfae X

/-- **Abstract Ellentuck Theorem, part 3** (Theorem 3.5(3)): every finite cover of a topological
Ramsey space by sets with the Baire property in `ellentuckTopology R` admits a homogeneous cone
`cone H ⊆ P i`. -/
theorem abstract_ellentuck_theorem_part3 {ι : Type*} [Finite ι] {P : ι → Set R}
    (hP : ∀ i : ι, @BaireMeasurableSet R (ellentuckTopology R) (P i))
    (hcov : (⋃ i : ι, P i) = Set.univ) : ∃ (H : R) (i : ι), cone H ⊆ P i :=
  abstractEllentuck_partition hP hcov

/-- Finite `Fin k` specialization of `abstract_ellentuck_theorem_part3`. -/
theorem abstract_ellentuck_theorem_part3_fin {k : ℕ} {P : Fin k → Set R}
    (hP : ∀ i : Fin k, @BaireMeasurableSet R (ellentuckTopology R) (P i))
    (hcov : (⋃ i : Fin k, P i) = Set.univ) : ∃ (H : R) (i : Fin k), cone H ⊆ P i :=
  abstractEllentuck_partition hP hcov

end AbstractEllentuckRecall

/-! ### Section 3 Definitions 3.1–3.3: Combinatorial Structures and Ramsey Spaces -/

/-- A **combinatorial structure** `(R, ≤, approx)` in the sense of Todorčević (Section 3,
`Topological_games_in_Ramsey_spaces__final_version_.tex` L359–363): a nonempty preordered
set `(R, ≤)` equipped with finite-approximation maps `approx : ℕ → R → AR` whose joint
range is `AR` (`AR = ran(r)`). -/
@[ext]
structure CombinatorialStructure (R : Type u) (AR : Type v) [Preorder R] where
  /-- The underlying set `R` of objects is nonempty. -/
  nonempty_space : Nonempty R
  /-- The `n`-th approximation map `approx n : R → AR`. -/
  approx : ℕ → R → AR
  /-- Every approximation `a : AR` arises as `approx n A` for some `n : ℕ` and `A : R`. -/
  surj_approx : ∀ a : AR, ∃ (n : ℕ) (A : R), approx n A = a

namespace CombinatorialStructure

section CombinatorialDefs

variable {R : Type u} {AR : Type v} [Preorder R]

/-- The basic Ellentuck set `[a, B] = {A : R | A ≤ B ∧ ∃ n : ℕ, C.approx n A = a}`
determined by a combinatorial structure `C`. -/
def matSet (C : CombinatorialStructure R AR) (a : AR) (B : R) : Set R :=
  {A : R | A ≤ B ∧ ∃ n : ℕ, C.approx n A = a}

/-- Definitional unfolding of `CombinatorialStructure.matSet`. -/
lemma matSet_def (C : CombinatorialStructure R AR) (a : AR) (B : R) :
    C.matSet a B = {A : R | A ≤ B ∧ ∃ n : ℕ, C.approx n A = a} := by
  rfl

/-- Membership characterization for `CombinatorialStructure.matSet`. -/
@[simp, grind =]
lemma mem_matSet_iff {C : CombinatorialStructure R AR} {a : AR} {A B : R} :
    A ∈ C.matSet a B ↔ A ≤ B ∧ ∃ n : ℕ, C.approx n A = a :=
  Iff.rfl

/-- The collection `{C.matSet a B | (C.matSet a B).Nonempty}` of nonempty basic Ellentuck sets
generating the Ellentuck topology of `C`. -/
def ellentuckBasis (C : CombinatorialStructure R AR) : Set (Set R) :=
  {U : Set R | ∃ (a : AR) (B : R), (C.matSet a B).Nonempty ∧ U = C.matSet a B}

/-- Definitional unfolding of `CombinatorialStructure.ellentuckBasis`. -/
lemma ellentuckBasis_def (C : CombinatorialStructure R AR) :
    C.ellentuckBasis =
      {U : Set R | ∃ (a : AR) (B : R), (C.matSet a B).Nonempty ∧ U = C.matSet a B} := by
  rfl

/-- Membership characterization for `CombinatorialStructure.ellentuckBasis`. -/
@[simp, grind =]
lemma mem_ellentuckBasis_iff {C : CombinatorialStructure R AR} {U : Set R} :
    U ∈ C.ellentuckBasis ↔
      ∃ (a : AR) (B : R), (C.matSet a B).Nonempty ∧ U = C.matSet a B :=
  Iff.rfl

/-- The **Ellentuck topology** on `R` generated by the basic Ellentuck sets of `C`. -/
@[instance_reducible]
def ellentuckTopology (C : CombinatorialStructure R AR) : TopologicalSpace R :=
  TopologicalSpace.generateFrom C.ellentuckBasis

/-- Definitional unfolding of `CombinatorialStructure.ellentuckTopology`. -/
lemma ellentuckTopology_def (C : CombinatorialStructure R AR) :
    C.ellentuckTopology = TopologicalSpace.generateFrom C.ellentuckBasis := by
  rfl

/-- Every basic Ellentuck set `C.matSet a B` is open in `C.ellentuckTopology`. -/
theorem isOpen_ellentuckTopology_matSet (C : CombinatorialStructure R AR) (a : AR) (B : R) :
    @IsOpen R C.ellentuckTopology (C.matSet a B) := by
  by_cases hne : (C.matSet a B).Nonempty
  · exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, B, hne, rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact @isOpen_empty R C.ellentuckTopology

/-- **Definition 3.1**: A subset `X : Set R` is **Ramsey** for a combinatorial structure `C` if
every nonempty basic set `C.matSet a A` admits `B ∈ C.matSet a A` such that `C.matSet a B ⊆ X` or
`Disjoint (C.matSet a B) X`. -/
def IsRamsey (C : CombinatorialStructure R AR) (X : Set R) : Prop :=
  ∀ (a : AR) (A : R), (C.matSet a A).Nonempty →
    ∃ B ∈ C.matSet a A, C.matSet a B ⊆ X ∨ Disjoint (C.matSet a B) X

/-- Definitional unfolding of `CombinatorialStructure.IsRamsey`. -/
lemma isRamsey_def (C : CombinatorialStructure R AR) (X : Set R) :
    C.IsRamsey X =
      (∀ (a : AR) (A : R), (C.matSet a A).Nonempty →
        ∃ B ∈ C.matSet a A, C.matSet a B ⊆ X ∨ Disjoint (C.matSet a B) X) := by
  rfl

/-- Characterization of `CombinatorialStructure.IsRamsey`. -/
@[simp, grind =]
lemma isRamsey_iff {C : CombinatorialStructure R AR} {X : Set R} :
    C.IsRamsey X ↔
      ∀ (a : AR) (A : R), (C.matSet a A).Nonempty →
        ∃ B ∈ C.matSet a A, C.matSet a B ⊆ X ∨ Disjoint (C.matSet a B) X :=
  Iff.rfl

/-- **Definition 3.1**: A subset `X : Set R` is **Ramsey null** for a combinatorial structure `C`
if every nonempty basic set `C.matSet a A` admits `B ∈ C.matSet a A` disjoint from `X`. -/
def IsRamseyNull (C : CombinatorialStructure R AR) (X : Set R) : Prop :=
  ∀ (a : AR) (A : R), (C.matSet a A).Nonempty →
    ∃ B ∈ C.matSet a A, Disjoint (C.matSet a B) X

/-- Definitional unfolding of `CombinatorialStructure.IsRamseyNull`. -/
lemma isRamseyNull_def (C : CombinatorialStructure R AR) (X : Set R) :
    C.IsRamseyNull X =
      (∀ (a : AR) (A : R), (C.matSet a A).Nonempty →
        ∃ B ∈ C.matSet a A, Disjoint (C.matSet a B) X) := by
  rfl

/-- Characterization of `CombinatorialStructure.IsRamseyNull`. -/
@[simp, grind =]
lemma isRamseyNull_iff {C : CombinatorialStructure R AR} {X : Set R} :
    C.IsRamseyNull X ↔
      ∀ (a : AR) (A : R), (C.matSet a A).Nonempty →
        ∃ B ∈ C.matSet a A, Disjoint (C.matSet a B) X :=
  Iff.rfl

/-- **Definition 3.2** (Todorčević): a combinatorial structure `C` endowed with
`C.ellentuckTopology` is a **topological Ramsey space** if every Baire-measurable subset is
`C.IsRamsey` and every meager subset is `C.IsRamseyNull`. -/
def IsTopologicalRamseySpace (C : CombinatorialStructure R AR) : Prop :=
  (∀ X : Set R, @BaireMeasurableSet R C.ellentuckTopology X → C.IsRamsey X) ∧
    (∀ X : Set R, @IsMeagre R C.ellentuckTopology X → C.IsRamseyNull X)

/-- Definitional unfolding of `CombinatorialStructure.IsTopologicalRamseySpace`. -/
lemma isTopologicalRamseySpace_def (C : CombinatorialStructure R AR) :
    C.IsTopologicalRamseySpace =
      ((∀ X : Set R, @BaireMeasurableSet R C.ellentuckTopology X → C.IsRamsey X) ∧
        (∀ X : Set R, @IsMeagre R C.ellentuckTopology X → C.IsRamseyNull X)) := by
  rfl

/-- Characterization of `CombinatorialStructure.IsTopologicalRamseySpace`. -/
@[simp, grind =]
lemma isTopologicalRamseySpace_iff {C : CombinatorialStructure R AR} :
    C.IsTopologicalRamseySpace ↔
      (∀ X : Set R, @BaireMeasurableSet R C.ellentuckTopology X → C.IsRamsey X) ∧
        (∀ X : Set R, @IsMeagre R C.ellentuckTopology X → C.IsRamseyNull X) :=
  Iff.rfl

end CombinatorialDefs

section AxiomatizedBridge

/-- The underlying `CombinatorialStructure R AR` of an axiomatized
`Descriptive.TopologicalRamseySpace R AR` (Definition 3.3 combines
`Descriptive.TopologicalRamseySpace` with `HasStrictFinitization`). -/
def ofTopologicalRamseySpace (R : Type u) (AR : Type v) [Preorder R] [TopologicalSpace R]
    [Preorder AR] [TopologicalRamseySpace R AR] : CombinatorialStructure R AR where
  nonempty_space := Descriptive.TopologicalRamseySpace.nonempty_space
  approx := Descriptive.TopologicalRamseySpace.approx
  surj_approx := Descriptive.TopologicalRamseySpace.surj_approx

/-- The approximation map of `ofTopologicalRamseySpace R AR` agrees with `approx`. -/
@[simp, grind =]
theorem approx_ofTopologicalRamseySpace {R : Type u} {AR : Type v} [Preorder R]
    [TopologicalSpace R] [Preorder AR] [TopologicalRamseySpace R AR] (n : ℕ) (A : R) :
    (ofTopologicalRamseySpace R AR).approx n A =
      Descriptive.TopologicalRamseySpace.approx n A := by
  rfl

/-- Basic Ellentuck sets of `ofTopologicalRamseySpace R AR` agree with `matSet`. -/
theorem matSet_ofTopologicalRamseySpace {R : Type u} {AR : Type v} [Preorder R]
    [TopologicalSpace R] [Preorder AR] [TopologicalRamseySpace R AR] (a : AR) (B : R) :
    (ofTopologicalRamseySpace R AR).matSet a B =
      Descriptive.TopologicalRamseySpace.matSet a B := by
  ext A
  simp only [mem_matSet_iff, approx_ofTopologicalRamseySpace,
    Descriptive.TopologicalRamseySpace.mem_matSet_iff]

/-- The Ellentuck basis of `ofTopologicalRamseySpace R AR` agrees with `ellentuckBasis R`. -/
theorem ellentuckBasis_ofTopologicalRamseySpace {R : Type u} {AR : Type v} [Preorder R]
    [TopologicalSpace R] [Preorder AR] [TopologicalRamseySpace R AR] :
    (ofTopologicalRamseySpace R AR).ellentuckBasis =
      Descriptive.TopologicalRamseySpace.ellentuckBasis R := by
  ext U
  simp only [mem_ellentuckBasis_iff, Descriptive.TopologicalRamseySpace.mem_ellentuckBasis_iff,
    matSet_ofTopologicalRamseySpace]

/-- The Ellentuck topology of `ofTopologicalRamseySpace R AR` agrees with
`ellentuckTopology R`. -/
theorem ellentuckTopology_ofTopologicalRamseySpace {R : Type u} {AR : Type v} [Preorder R]
    [TopologicalSpace R] [Preorder AR] [TopologicalRamseySpace R AR] :
    (ofTopologicalRamseySpace R AR).ellentuckTopology =
      Descriptive.TopologicalRamseySpace.ellentuckTopology R := by
  rw [ellentuckTopology_def, Descriptive.TopologicalRamseySpace.ellentuckTopology_def,
    ellentuckBasis_ofTopologicalRamseySpace]

/-- Ramseyness on `ofTopologicalRamseySpace R AR` agrees with `IsCompletelyRamsey`. -/
theorem isRamsey_ofTopologicalRamseySpace_iff {R : Type u} {AR : Type v} [Preorder R]
    [TopologicalSpace R] [Preorder AR] [TopologicalRamseySpace R AR] {X : Set R} :
    (ofTopologicalRamseySpace R AR).IsRamsey X ↔
      Descriptive.TopologicalRamseySpace.IsCompletelyRamsey X := by
  rw [isRamsey_iff, isCompletelyRamsey_iff_matSet_nonempty]
  simp only [matSet_ofTopologicalRamseySpace]
  constructor
  · intro h a B hne
    obtain ⟨A, hAB, hAlt⟩ := h a B hne
    have hAB' := Descriptive.TopologicalRamseySpace.mem_matSet_iff.mp hAB
    exact ⟨A, hAB'.1, ⟨A, Descriptive.TopologicalRamseySpace.mem_matSet_iff.mpr
      ⟨le_rfl, hAB'.2⟩⟩, hAlt⟩
  · intro h a B hne
    obtain ⟨A, hAB, ⟨C, hCA⟩, hAlt⟩ := h a B hne
    have hCB : C ∈ Descriptive.TopologicalRamseySpace.matSet a B :=
      Descriptive.TopologicalRamseySpace.matSet_mono_right a hAB hCA
    have hsub : Descriptive.TopologicalRamseySpace.matSet a C ⊆
        Descriptive.TopologicalRamseySpace.matSet a A :=
      Descriptive.TopologicalRamseySpace.matSet_mono_right a
        (Descriptive.TopologicalRamseySpace.mem_matSet_iff.mp hCA).1
    exact ⟨C, hCB, hAlt.imp (fun hsubA ↦ hsub.trans hsubA) (fun hdisjA ↦ hdisjA.mono_left hsub)⟩

/-- Ramsey-nullness on `ofTopologicalRamseySpace R AR` agrees with `IsRamseyNull`. -/
theorem isRamseyNull_ofTopologicalRamseySpace_iff {R : Type u} {AR : Type v} [Preorder R]
    [TopologicalSpace R] [Preorder AR] [TopologicalRamseySpace R AR] {X : Set R} :
    (ofTopologicalRamseySpace R AR).IsRamseyNull X ↔
      Descriptive.TopologicalRamseySpace.IsRamseyNull X := by
  rw [isRamseyNull_iff, isRamseyNull_iff_matSet_nonempty]
  simp only [matSet_ofTopologicalRamseySpace]
  constructor
  · intro h a B hne
    obtain ⟨A, hAB, hdisj⟩ := h a B hne
    have hAB' := Descriptive.TopologicalRamseySpace.mem_matSet_iff.mp hAB
    exact ⟨A, hAB'.1, ⟨A, Descriptive.TopologicalRamseySpace.mem_matSet_iff.mpr
      ⟨le_rfl, hAB'.2⟩⟩, hdisj⟩
  · intro h a B hne
    obtain ⟨A, hAB, ⟨C, hCA⟩, hdisj⟩ := h a B hne
    have hCB : C ∈ Descriptive.TopologicalRamseySpace.matSet a B :=
      Descriptive.TopologicalRamseySpace.matSet_mono_right a hAB hCA
    have hsub : Descriptive.TopologicalRamseySpace.matSet a C ⊆
        Descriptive.TopologicalRamseySpace.matSet a A :=
      Descriptive.TopologicalRamseySpace.matSet_mono_right a
        (Descriptive.TopologicalRamseySpace.mem_matSet_iff.mp hCA).1
    exact ⟨C, hCB, hdisj.mono_left hsub⟩

end AxiomatizedBridge

end CombinatorialStructure

/-- Every axiomatized topological Ramsey space (Definition 3.3,
`Descriptive.TopologicalRamseySpace` together with `HasStrictFinitization`) induces a topological
Ramsey space in the sense of Todorčević (Definition 3.2), by Theorem 3.5. -/
theorem isTopologicalRamseySpace_of_axiomatized {R : Type u} {AR : Type v} [Preorder R]
    [TopologicalSpace R] [Preorder AR] [TopologicalRamseySpace R AR] :
    (CombinatorialStructure.ofTopologicalRamseySpace R AR).IsTopologicalRamseySpace := by
  rw [CombinatorialStructure.isTopologicalRamseySpace_iff]
  refine ⟨fun X hX ↦ ?_, fun X hX ↦ ?_⟩
  · rw [CombinatorialStructure.ellentuckTopology_ofTopologicalRamseySpace] at hX
    rw [CombinatorialStructure.isRamsey_ofTopologicalRamseySpace_iff]
    exact ((abstract_ellentuck_theorem_part2 X).out 3 1).mp hX
  · rw [CombinatorialStructure.ellentuckTopology_ofTopologicalRamseySpace] at hX
    rw [CombinatorialStructure.isRamseyNull_ofTopologicalRamseySpace_iff]
    exact ((abstract_ellentuck_theorem_part1 X).out 3 1).mp hX

private structure FinSuppBool : Type where
  toFun : ℕ → Bool
  eventually_false : ∃ N : ℕ, ∀ n ≥ N, toFun n = false

private lemma finSuppBool_ext {A B : FinSuppBool} (h : A.toFun = B.toFun) : A = B := by
  cases A
  cases B
  simp only [FinSuppBool.mk.injEq]
  exact h

private def finSuppApprox (n : ℕ) (x : FinSuppBool) : List Bool :=
  (List.range n).map (fun i ↦ x.toFun i)

private lemma finSuppApprox_surj (a : List Bool) :
    ∃ (n : ℕ) (A : FinSuppBool), finSuppApprox n A = a := by
  refine ⟨a.length, ⟨fun i ↦ if i < a.length then a[i]! else false,
    a.length, fun m hm ↦ by simp [Nat.not_lt.mpr hm]⟩, ?_⟩
  refine List.ext_getElem (by simp [finSuppApprox]) fun i _ hi2 ↦ ?_
  simp [finSuppApprox, hi2]

private lemma infinite_finSuppBool : Infinite FinSuppBool :=
  Infinite.of_injective
    (fun n : ℕ ↦ (⟨fun k ↦ decide (k = n), n + 1,
      fun m hm ↦ decide_eq_false (Nat.ne_of_gt hm)⟩ : FinSuppBool))
    fun n₁ n₂ h ↦ by
      have h1 : decide (n₁ = n₁) = decide (n₁ = n₂) :=
        congrArg (fun x : FinSuppBool ↦ x.toFun n₁) h
      simpa using h1

private def finSuppStructure :
    @CombinatorialStructure FinSuppBool (List Bool) (eqPreorder FinSuppBool) :=
  @CombinatorialStructure.mk FinSuppBool (List Bool) (eqPreorder FinSuppBool)
    ⟨⟨fun _ ↦ false, 0, fun _ _ ↦ rfl⟩⟩ finSuppApprox finSuppApprox_surj

private lemma finSuppStructure_approx :
    (@CombinatorialStructure.approx FinSuppBool (List Bool) (eqPreorder FinSuppBool)
      finSuppStructure) = finSuppApprox := by
  rfl

private lemma finSuppStructure_matSet_subset_singleton (a : List Bool) (B : FinSuppBool) :
    @CombinatorialStructure.matSet FinSuppBool (List Bool) (eqPreorder FinSuppBool)
      finSuppStructure a B ⊆ {B} := by
  let _ : Preorder FinSuppBool := eqPreorder FinSuppBool
  intro A hA
  rw [CombinatorialStructure.mem_matSet_iff] at hA
  exact (eqPreorder_le_iff A B).mp hA.1

private lemma finSuppStructure_matSet_zero (B : FinSuppBool) :
    @CombinatorialStructure.matSet FinSuppBool (List Bool) (eqPreorder FinSuppBool)
      finSuppStructure (finSuppApprox 0 B) B = {B} := by
  let _ : Preorder FinSuppBool := eqPreorder FinSuppBool
  ext A
  refine ⟨fun hA ↦ finSuppStructure_matSet_subset_singleton _ _ hA, fun hA ↦ ?_⟩
  rcases hA with rfl
  rw [CombinatorialStructure.mem_matSet_iff]
  refine ⟨le_rfl, 0, ?_⟩
  rw [finSuppStructure_approx]

private lemma finSuppStructure_isOpen_all (S : Set FinSuppBool) :
    @IsOpen FinSuppBool
      (@CombinatorialStructure.ellentuckTopology FinSuppBool (List Bool)
        (eqPreorder FinSuppBool) finSuppStructure)
      S := by
  let _ : Preorder FinSuppBool := eqPreorder FinSuppBool
  let _ : TopologicalSpace FinSuppBool := finSuppStructure.ellentuckTopology
  refine isOpen_iff_forall_mem_open.mpr fun B hB ↦ ⟨{B}, Set.singleton_subset_iff.mpr hB, ?_, rfl⟩
  rw [← finSuppStructure_matSet_zero B]
  exact finSuppStructure.isOpen_ellentuckTopology_matSet (finSuppApprox 0 B) B

private lemma finSuppStructure_isTopologicalRamseySpace :
    @CombinatorialStructure.IsTopologicalRamseySpace FinSuppBool (List Bool)
      (eqPreorder FinSuppBool) finSuppStructure := by
  let _ : Preorder FinSuppBool := eqPreorder FinSuppBool
  rw [CombinatorialStructure.isTopologicalRamseySpace_iff]
  refine ⟨fun X _ a A hne ↦ ?_, fun X hX ↦ ?_⟩
  · obtain ⟨B, hBA⟩ := hne
    have hEq : B = A := finSuppStructure_matSet_subset_singleton a A hBA
    subst hEq
    have hmat : finSuppStructure.matSet a B = {B} :=
      Set.Subset.antisymm (finSuppStructure_matSet_subset_singleton a B)
        (Set.singleton_subset_iff.mpr hBA)
    refine ⟨B, hBA, ?_⟩
    by_cases hBX : B ∈ X
    · exact Or.inl (hmat ▸ Set.singleton_subset_iff.mpr hBX)
    · exact Or.inr (hmat ▸ Set.disjoint_singleton_left.mpr hBX)
  · have hnd_empty : ∀ S : Set FinSuppBool,
        @IsNowhereDense FinSuppBool finSuppStructure.ellentuckTopology S → S = ∅ := fun S hS ↦ by
      let _ : TopologicalSpace FinSuppBool := finSuppStructure.ellentuckTopology
      have hcl : IsClosed S := isOpen_compl_iff.mp (finSuppStructure_isOpen_all Sᶜ)
      have hInt : interior (closure S) = S := by
        rw [hcl.closure_eq, (finSuppStructure_isOpen_all S).interior_eq]
      exact hInt ▸ hS
    obtain ⟨T, hT_nd, _, hsub⟩ :=
      (@isMeagre_iff_countable_union_isNowhereDense FinSuppBool
        finSuppStructure.ellentuckTopology X).mp hX
    have hX_empty : X = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      obtain ⟨S, hST, hxS⟩ := Set.mem_sUnion.mp (hsub hx)
      rw [hnd_empty S (hT_nd S hST)] at hxS
      exact hxS
    subst hX_empty
    intro a A ⟨B, hBA⟩
    exact ⟨B, hBA, disjoint_bot_right⟩

/-- **Non-axiomatized Todorčević topological Ramsey space witness**: there exists an infinite
combinatorial structure satisfying Todorčević's Definition 3.2 (and even the metrization axioms
**A.1(1)–(3)**) that cannot arise from any axiomatized `Descriptive.TopologicalRamseySpace` with
the same approximation maps (because metric closedness in `ℕ → AR` fails). -/
theorem exists_nonAxiomatized_todorcevicTopologicalRamseySpace :
    ∃ (R : Type) (AR : Type) (pR : Preorder R) (C : CombinatorialStructure R AR),
      Infinite R ∧
      C.IsTopologicalRamseySpace ∧
      (∀ A B : R, C.approx 0 A = C.approx 0 B) ∧
      (∀ {A B : R}, (∀ n, C.approx n A = C.approx n B) → A = B) ∧
      (∀ {n m : ℕ} {A B : R}, C.approx n A = C.approx m B →
        n = m ∧ ∀ i < n, C.approx i A = C.approx i B) ∧
      ∀ [TopologicalSpace R] [Preorder AR] (h : @TopologicalRamseySpace R AR pR _ _),
        h.approx ≠ C.approx := by
  refine ⟨FinSuppBool, List Bool, eqPreorder FinSuppBool, finSuppStructure,
    infinite_finSuppBool, finSuppStructure_isTopologicalRamseySpace, ?_, ?_, ?_, ?_⟩
  · intro _ _
    rw [finSuppStructure_approx]
    rfl
  · intro A B h
    refine finSuppBool_ext (funext fun i ↦ ?_)
    have hi := congrArg (fun l : List Bool ↦ l[i]?) (h (i + 1))
    rw [finSuppStructure_approx] at hi
    simpa [finSuppApprox, Nat.lt_succ_self i] using hi
  · intro n m A B h
    rw [finSuppStructure_approx] at h ⊢
    have hlen : n = m := by
      simpa [finSuppApprox] using congrArg List.length h
    subst hlen
    refine ⟨rfl, fun i hi ↦ ?_⟩
    refine List.map_congr_left fun j hj ↦ ?_
    have hj_lt : j < n := (List.mem_range.mp hj).trans hi
    have hjq := congrArg (fun l : List Bool ↦ l[j]?) h
    simpa [finSuppApprox, hj_lt] using hjq
  · intro _ _ h heq
    have heq' : h.approx = finSuppApprox := heq.trans finSuppStructure_approx
    let α : ℕ → List Bool := fun n ↦ List.replicate n true
    have hpref : ∀ n : ℕ, ∃ A : FinSuppBool, ∀ i ≤ n, h.approx i A = α i := fun n ↦ by
      let A : FinSuppBool := ⟨fun j ↦ decide (j < n), n, fun m hm ↦ by simp [Nat.not_lt.mpr hm]⟩
      refine ⟨A, fun i hi ↦ ?_⟩
      have hEq : h.approx i A = finSuppApprox i A := congrArg (fun f ↦ f i A) heq'
      rw [hEq]
      refine List.eq_replicate_iff.mpr ⟨by simp [finSuppApprox], fun b hb ↦ ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
      exact decide_eq_true ((List.mem_range.mp hj).trans_le hi)
    obtain ⟨L, hL⟩ := h.closed_in_baire α hpref
    obtain ⟨N, hN⟩ := L.2
    have hN1 : finSuppApprox (N + 1) L = List.replicate (N + 1) true :=
      (congrArg (fun f ↦ f (N + 1) L) heq').symm.trans (hL (N + 1))
    have hget := congrArg (fun l : List Bool ↦ l[N]?) hN1
    have hfalse : L.toFun N = false := hN N le_rfl
    simp [finSuppApprox, hfalse] at hget

end Papers.arxiv_2305_09611

end

