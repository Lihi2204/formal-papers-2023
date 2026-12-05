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

import Mathlib.Tactic.FinCases

/-!
# The $2_{41}$ Polytope on $S^7$ and the $E_8$ Minimal-Vector Code

Constructs the normalized $E_8$ minimal-vector code $\overline{\omega}_{240} \subset S^7$ and the
$2_{41}$ polytope $\overline{\omega}_{2160} \subset S^7$ from Section 4 of Sergiy Borodachov's
paper *"Universal minima of potentials of certain spherical designs contained in the fewest
parallel hyperplanes"* (`arXiv:2301.06623`), together with their explicit finite-set integer models,
cardinalities, antipodal invariance, and summation bridges, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2301.06623».e8RootSet`, `Papers.«arxiv-2301.06623».omega240`: the normalized
  minimal nonzero vectors $\overline{\omega}_{240} \subset S^7$ of the $E_8$ lattice (`240`
  points).
* `Papers.«arxiv-2301.06623».polytope241Set`, `Papers.«arxiv-2301.06623».omega2160`: the
  $2_{41}$ polytope $\overline{\omega}_{2160} \subset S^7$ (Types I, II, and III; `2160` points).
* `Papers.«arxiv-2301.06623».polytope241IntFinset`,
  `Papers.«arxiv-2301.06623».poly241ToSphere`,
  `Papers.«arxiv-2301.06623».sum_omega2160_eq_sum_intFinset`,
  `Papers.«arxiv-2301.06623».sum_omega2160_double_eq_intDot8`: scaled integer-coordinate model
  and double-sum bridge used in `Polytope241Theorems`.

## Source correspondence & errata

* `main.tex` lines 466–474. Source discrepancies: None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_06623

open Finset Polynomial Quadrature Set
open scoped RealInnerProductSpace

/-! ### 1. Coordinate Carriers, $E_8$ Lattice, and $\overline{\omega}_{240}$ -/

private abbrev R8 := EuclideanSpace ℝ (Fin 8)

private lemma r8_norm_sq_eq (v : R8) : ‖v‖ ^ 2 = ∑ i : Fin 8, (v i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma r8_mem_sphere_iff (v : R8) :
    v ∈ Metric.sphere (0 : R8) 1 ↔ ∑ i : Fin 8, (v i) ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, ← r8_norm_sq_eq]
  constructor
  · intro h; rw [h, one_pow]
  · intro h; nlinarith [norm_nonneg v]

private lemma r8_inner_eq (u v : R8) : ⟪u, v⟫ = ∑ i : Fin 8, u i * v i := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [RCLike.inner_apply, mul_comm]

/-- Integer dot product in `ℤ^8`. -/
def intDot8 (v w : Fin 8 → ℤ) : ℤ := ∑ i : Fin 8, v i * w i

/-- Definitional unfolding of `intDot8`. -/
theorem intDot8_def (v w : Fin 8 → ℤ) : intDot8 v w = ∑ i : Fin 8, v i * w i := by rfl

/-- Symmetry of `intDot8`. -/
theorem intDot8_comm (v w : Fin 8 → ℤ) : intDot8 v w = intDot8 w v := by
  simp only [intDot8_def, mul_comm]

/-- Embed an integer vector `v : Fin 8 → ℤ` into `ℝ^8` scaled by `c : ℝ`. -/
def vecOfIntScaled (c : ℝ) (v : Fin 8 → ℤ) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 (fun i : Fin 8 ↦ c * (v i : ℝ))

/-- Definitional unfolding of `vecOfIntScaled`. -/
theorem vecOfIntScaled_def (c : ℝ) (v : Fin 8 → ℤ) :
    vecOfIntScaled c v = WithLp.toLp 2 (fun i : Fin 8 ↦ c * (v i : ℝ)) := by rfl

/-- Coordinate evaluation of `vecOfIntScaled`. -/
@[simp, grind =]
theorem vecOfIntScaled_apply (c : ℝ) (v : Fin 8 → ℤ) (i : Fin 8) :
    vecOfIntScaled c v i = c * (v i : ℝ) := by rfl

/-- Inner product of two scaled integer vectors. -/
theorem inner_vecOfIntScaled (c₁ c₂ : ℝ) (v w : Fin 8 → ℤ) :
    ⟪vecOfIntScaled c₁ v, vecOfIntScaled c₂ w⟫ = (c₁ * c₂) * (intDot8 v w : ℝ) := by
  rw [r8_inner_eq, intDot8_def, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [vecOfIntScaled_apply, Int.cast_mul]
  ring

/-- Squared Euclidean norm of a scaled integer vector. -/
theorem norm_sq_vecOfIntScaled (c : ℝ) (v : Fin 8 → ℤ) :
    ‖vecOfIntScaled c v‖ ^ 2 = c ^ 2 * (intDot8 v v : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_vecOfIntScaled]; ring

/-- Injectivity of `vecOfIntScaled c` for nonzero scale `c`. -/
theorem vecOfIntScaled_injective {c : ℝ} (hc : c ≠ 0) :
    Function.Injective (vecOfIntScaled c) := by
  intro v w h
  ext i
  have hi := congrArg (fun u : R8 ↦ u i) h
  simp only [vecOfIntScaled_apply] at hi
  exact Int.cast_injective (mul_left_cancel₀ hc hi)

/-- Unit-sphere membership criterion for a scaled integer vector. -/
theorem mem_sphere_of_vecOfIntScaled {c : ℝ} {v : Fin 8 → ℤ}
    (hc : c ^ 2 * (intDot8 v v : ℝ) = 1) :
    vecOfIntScaled c v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 8)) 1 := by
  rw [r8_mem_sphere_iff, ← r8_norm_sq_eq, norm_sq_vecOfIntScaled, hc]

/-! #### 1A. The $E_8$ Minimal Vectors $\overline{\omega}_{240}$ -/

/-- The $112$-element Type-1 part of $\overline{\omega}_{240}$: two coordinates `± 1/√2` and six
zero coordinates (`main.tex:470`). -/
def e8Type1Set : Set (UnitSphere 7) :=
  {x : UnitSphere 7 |
    (Finset.univ.filter fun i : Fin 8 ↦ (x : EuclideanSpace ℝ (Fin 8)) i ≠ 0).card = 2 ∧
      ∀ i : Fin 8,
        (x : EuclideanSpace ℝ (Fin 8)) i = 0 ∨
          (x : EuclideanSpace ℝ (Fin 8)) i = 1 / Real.sqrt 2 ∨
          (x : EuclideanSpace ℝ (Fin 8)) i = -(1 / Real.sqrt 2)}

/-- Definitional unfolding of `e8Type1Set`. -/
theorem e8Type1Set_def :
    e8Type1Set =
      {x : UnitSphere 7 |
        (Finset.univ.filter fun i : Fin 8 ↦ (x : EuclideanSpace ℝ (Fin 8)) i ≠ 0).card = 2 ∧
          ∀ i : Fin 8,
            (x : EuclideanSpace ℝ (Fin 8)) i = 0 ∨
              (x : EuclideanSpace ℝ (Fin 8)) i = 1 / Real.sqrt 2 ∨
              (x : EuclideanSpace ℝ (Fin 8)) i = -(1 / Real.sqrt 2)} := by rfl

/-- Membership characterization for `e8Type1Set`. -/
@[simp, grind =]
theorem mem_e8Type1Set_iff (x : UnitSphere 7) :
    x ∈ e8Type1Set ↔
      (Finset.univ.filter fun i : Fin 8 ↦ (x : EuclideanSpace ℝ (Fin 8)) i ≠ 0).card = 2 ∧
        ∀ i : Fin 8,
          (x : EuclideanSpace ℝ (Fin 8)) i = 0 ∨
            (x : EuclideanSpace ℝ (Fin 8)) i = 1 / Real.sqrt 2 ∨
            (x : EuclideanSpace ℝ (Fin 8)) i = -(1 / Real.sqrt 2) := by rfl

/-- The $128$-element $8$-demicube part of $\overline{\omega}_{240}$: all eight coordinates
`± 1/(2√2)` with an even number of minus signs (`main.tex:470`). -/
def e8Type2Set : Set (UnitSphere 7) :=
  {x : UnitSphere 7 |
    (∀ i : Fin 8,
        (x : EuclideanSpace ℝ (Fin 8)) i = 1 / (2 * Real.sqrt 2) ∨
          (x : EuclideanSpace ℝ (Fin 8)) i = -(1 / (2 * Real.sqrt 2))) ∧
      Even (Finset.univ.filter fun i : Fin 8 ↦ (x : EuclideanSpace ℝ (Fin 8)) i < 0).card}

/-- Definitional unfolding of `e8Type2Set`. -/
theorem e8Type2Set_def :
    e8Type2Set =
      {x : UnitSphere 7 |
        (∀ i : Fin 8,
            (x : EuclideanSpace ℝ (Fin 8)) i = 1 / (2 * Real.sqrt 2) ∨
              (x : EuclideanSpace ℝ (Fin 8)) i = -(1 / (2 * Real.sqrt 2))) ∧
          Even (Finset.univ.filter fun i : Fin 8 ↦ (x : EuclideanSpace ℝ (Fin 8)) i < 0).card} := by
  rfl

/-- Membership characterization for `e8Type2Set`. -/
@[simp, grind =]
theorem mem_e8Type2Set_iff (x : UnitSphere 7) :
    x ∈ e8Type2Set ↔
      (∀ i : Fin 8,
          (x : EuclideanSpace ℝ (Fin 8)) i = 1 / (2 * Real.sqrt 2) ∨
            (x : EuclideanSpace ℝ (Fin 8)) i = -(1 / (2 * Real.sqrt 2))) ∧
        Even (Finset.univ.filter fun i : Fin 8 ↦ (x : EuclideanSpace ℝ (Fin 8)) i < 0).card := by
  rfl

/-- **The normalized $E_8$ minimal-vector code** $\overline{\omega}_{240} \subset S^7$
(`main.tex:469–470`). -/
def e8RootSet : Set (UnitSphere 7) := e8Type1Set ∪ e8Type2Set

/-- Definitional unfolding of `e8RootSet`. -/
theorem e8RootSet_def : e8RootSet = (e8Type1Set ∪ e8Type2Set) := by rfl

/-- Membership characterization for `e8RootSet`. -/
@[simp, grind =]
theorem mem_e8RootSet_iff (x : UnitSphere 7) :
    x ∈ e8RootSet ↔ x ∈ e8Type1Set ∨ x ∈ e8Type2Set := by rfl

/-- Negation preserves `e8RootSet`. -/
theorem neg_mem_e8RootSet_iff (x : UnitSphere 7) : -x ∈ e8RootSet ↔ x ∈ e8RootSet := by
  have hneg : ∀ y : UnitSphere 7, y ∈ e8RootSet → -y ∈ e8RootSet := by
    intro y hy
    rcases hy with hy1 | hy2
    · left
      rw [mem_e8Type1Set_iff] at hy1 ⊢
      refine ⟨?_, fun i ↦ ?_⟩
      · convert hy1.1 using 2
        ext i; simp
      · rcases hy1.2 i with h0 | h1 | h2
        · left; rw [coe_neg_sphere, PiLp.neg_apply, h0, neg_zero]
        · right; right; rw [coe_neg_sphere, PiLp.neg_apply, h1]
        · right; left; rw [coe_neg_sphere, PiLp.neg_apply, h2, neg_neg]
    · right
      rw [mem_e8Type2Set_iff] at hy2 ⊢
      refine ⟨fun i ↦ ?_, ?_⟩
      · rcases hy2.1 i with h1 | h2
        · right; rw [coe_neg_sphere, PiLp.neg_apply, h1]
        · left; rw [coe_neg_sphere, PiLp.neg_apply, h2, neg_neg]
      · have hcompl :
            (Finset.univ.filter fun i : Fin 8 ↦ ((-y : UnitSphere 7) : R8) i < 0) =
              (Finset.univ.filter fun i : Fin 8 ↦ (y : R8) i < 0)ᶜ := by
          ext i
          have hsq : 0 < 1 / (2 * Real.sqrt 2) := by positivity
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
            coe_neg_sphere, PiLp.neg_apply, neg_lt_zero]
          rcases hy2.1 i with h | h <;> rw [h] <;> constructor <;> intro hlt <;> linarith
        rw [hcompl, Finset.card_compl, Fintype.card_fin]
        rcases hy2.2 with ⟨k, hk⟩
        exact ⟨4 - k, by omega⟩
  exact ⟨fun hx ↦ neg_neg x ▸ hneg (-x) hx, hneg x⟩

private def vecE8Type1 (S T : Finset (Fin 8)) (i : Fin 8) : ℤ :=
  if i ∈ S then (if i ∈ T then -1 else 1) else 0

private lemma intDot8_vecE8Type1 {S T : Finset (Fin 8)} (hS : S.card = 2) :
    intDot8 (vecE8Type1 S T) (vecE8Type1 S T) = 2 := by
  have hsq : ∀ i : Fin 8,
      vecE8Type1 S T i * vecE8Type1 S T i = if i ∈ S then (1 : ℤ) else 0 := by
    intro i; unfold vecE8Type1; split_ifs <;> norm_num
  rw [intDot8, Finset.sum_congr rfl fun i _ ↦ hsq i, Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.univ_inter, hS]
  norm_num

private noncomputable def e8Type1IntFinset : Finset (Fin 8 → ℤ) := by
  classical
  exact ((Finset.univ : Finset (Fin 8)).powersetCard 2).biUnion fun S ↦
    S.powerset.image (vecE8Type1 S)

private lemma mem_e8Type1IntFinset_norm {v : Fin 8 → ℤ} (hv : v ∈ e8Type1IntFinset) :
    intDot8 v v = 2 := by
  classical
  simp only [e8Type1IntFinset, Finset.mem_biUnion, Finset.mem_powersetCard,
    Finset.subset_univ, true_and, Finset.mem_image] at hv
  rcases hv with ⟨S, hS, T, _, rfl⟩
  exact intDot8_vecE8Type1 hS

private noncomputable def e8Type1IntToSphere {v : Fin 8 → ℤ} (hv : v ∈ e8Type1IntFinset) :
    UnitSphere 7 :=
  ⟨vecOfIntScaled (1 / Real.sqrt 2) v,
    mem_sphere_of_vecOfIntScaled (by
      rw [mem_e8Type1IntFinset_norm hv, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      norm_num)⟩

private noncomputable def e8Type1Finset : Finset (UnitSphere 7) := by
  classical
  exact e8Type1IntFinset.attach.image fun v ↦ e8Type1IntToSphere v.2

private def vecE8Type2 (T' : Finset (Fin 8)) (i : Fin 8) : ℤ :=
  if i ∈ (if Even T'.card then T' else insert 0 T') then -1 else 1

private lemma intDot8_vecE8Type2 (T' : Finset (Fin 8)) :
    intDot8 (vecE8Type2 T') (vecE8Type2 T') = 8 := by
  have hsq : ∀ i : Fin 8, vecE8Type2 T' i * vecE8Type2 T' i = 1 := by
    intro i; unfold vecE8Type2; split_ifs <;> norm_num
  simp [intDot8, hsq]

private noncomputable def e8Type2Sphere (T' : Finset (Fin 8)) : UnitSphere 7 :=
  ⟨vecOfIntScaled (1 / (2 * Real.sqrt 2)) (vecE8Type2 T'),
    mem_sphere_of_vecOfIntScaled (by
      rw [intDot8_vecE8Type2 T', div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num)⟩

private noncomputable def e8Type2Finset : Finset (UnitSphere 7) := by
  classical
  exact (((Finset.univ : Finset (Fin 8)).erase 0).powerset).image e8Type2Sphere

private lemma coe_e8Type1Finset : (e8Type1Finset : Set (UnitSphere 7)) = e8Type1Set := by
  classical
  ext x
  simp only [Finset.mem_coe, e8Type1Finset, Finset.mem_image, Finset.mem_attach, true_and,
    Subtype.exists, mem_e8Type1Set_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩
    simp only [e8Type1IntFinset, Finset.mem_biUnion, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, Finset.mem_image] at hv
    rcases hv with ⟨S, hS, T, _, rfl⟩
    refine ⟨?_, fun i ↦ ?_⟩
    · convert hS using 2
      ext i
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, e8Type1IntToSphere, vecOfIntScaled_apply, vecE8Type1]
      by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;> simp [hiS, hiT]
    · simp only [e8Type1IntToSphere, vecOfIntScaled_apply, vecE8Type1]
      split_ifs with hiS hiT
      · right; right; simp
      · right; left; simp
      · left; simp
  · rintro ⟨hcard, hcoord⟩
    let S := Finset.univ.filter fun i : Fin 8 ↦ (x : R8) i ≠ 0
    let T := S.filter fun i : Fin 8 ↦ (x : R8) i = -(1 / Real.sqrt 2)
    have hmem : vecE8Type1 S T ∈ e8Type1IntFinset := by
      simp only [e8Type1IntFinset, Finset.mem_biUnion, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, Finset.mem_image]
      exact ⟨S, hcard, T, Finset.mem_powerset.mpr (Finset.filter_subset _ S), rfl⟩
    refine ⟨vecE8Type1 S T, hmem, Subtype.ext ?_⟩
    ext i
    simp only [e8Type1IntToSphere, vecOfIntScaled_apply, vecE8Type1]
    have hpos : 0 < 1 / Real.sqrt 2 := by positivity
    by_cases hiS : i ∈ S
    · have hne : (x : R8) i ≠ 0 := (Finset.mem_filter.mp hiS).2
      rcases hcoord i with h0 | h1 | h2
      · exact absurd h0 hne
      · have hiT : i ∉ T := fun hm ↦ by
          have := (Finset.mem_filter.mp hm).2
          linarith
        simp [hiS, hiT, h1]
      · have hiT : i ∈ T := Finset.mem_filter.mpr ⟨hiS, h2⟩
        simp [hiS, hiT, h2]
    · have heq : (x : R8) i = 0 := by
        by_contra hne
        exact hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      simp [hiS, heq]

private lemma coe_e8Type2Finset : (e8Type2Finset : Set (UnitSphere 7)) = e8Type2Set := by
  classical
  ext x
  simp only [Finset.mem_coe, e8Type2Finset, Finset.mem_image, Finset.mem_powerset,
    Finset.subset_erase, Finset.subset_univ, true_and, mem_e8Type2Set_iff]
  constructor
  · rintro ⟨T', hT', rfl⟩
    refine ⟨fun i ↦ ?_, ?_⟩
    · simp only [e8Type2Sphere, vecOfIntScaled_apply, vecE8Type2]
      by_cases hi : i ∈ (if Even T'.card then T' else insert 0 T') <;> simp [hi]
    · have hflt :
          (Finset.univ.filter fun i : Fin 8 ↦ (e8Type2Sphere T' : R8) i < 0) =
            if Even T'.card then T' else insert 0 T' := by
        ext i
        rw [Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, e8Type2Sphere, vecOfIntScaled_apply, vecE8Type2]
        by_cases hi : i ∈ (if Even T'.card then T' else insert 0 T')
        · refine ⟨fun _ ↦ hi, fun _ ↦ ?_⟩
          simp only [hi, ↓reduceIte, Int.cast_neg, Int.cast_one, mul_neg, mul_one, neg_lt_zero]
          positivity
        · refine ⟨fun h ↦ ?_, fun h ↦ absurd h hi⟩
          simp only [hi, ↓reduceIte, Int.cast_one, mul_one] at h
          exfalso
          have hpos : 0 < 1 / (2 * Real.sqrt 2) := by positivity
          linarith
      rw [hflt]
      split_ifs with he
      · exact he
      · rw [Finset.card_insert_of_notMem hT']
        rw [Nat.not_even_iff_odd] at he
        exact he.add_one
  · rintro ⟨hcoord, heven⟩
    let T := Finset.univ.filter fun i : Fin 8 ↦ (x : R8) i < 0
    let T' := T.erase 0
    change Even T.card at heven
    refine ⟨T', Finset.notMem_erase 0 T, Subtype.ext ?_⟩
    have hTeq : (if Even T'.card then T' else insert 0 T') = T := by
      by_cases hmem : 0 ∈ T
      · have hne : ¬ Even T'.card := by
          have hc : T.card = T'.card + 1 := (Finset.card_erase_add_one hmem).symm
          intro he
          rcases he with ⟨k, hk⟩
          rcases heven with ⟨m, hm⟩
          omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, Finset.insert_erase hmem]
      · have he : Even T'.card := by
          dsimp only [T']
          rw [Finset.erase_eq_of_notMem hmem]
          exact heven
        rw [ite_eq_left_iff.mpr fun h ↦ absurd he h]
        dsimp only [T']
        exact Finset.erase_eq_of_notMem hmem
    ext i
    simp only [e8Type2Sphere, vecOfIntScaled_apply, vecE8Type2, hTeq]
    have hpos : 0 < 1 / (2 * Real.sqrt 2) := by positivity
    rcases hcoord i with h1 | h2
    · have hiT : i ∉ T := fun hm ↦ by
        have := (Finset.mem_filter.mp hm).2
        linarith
      simp [hiT, h1]
    · have hiT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by linarith⟩
      simp [hiT, h2]

private lemma e8Type1Finset_card : e8Type1Finset.card = 112 := by
  classical
  have hcard_int : e8Type1IntFinset.card = 112 := by
    unfold e8Type1IntFinset
    rw [Finset.card_biUnion]
    · have hterm : ∀ S ∈ (Finset.univ : Finset (Fin 8)).powersetCard 2,
          (S.powerset.image (vecE8Type1 S)).card = 4 := by
        intro S hS
        have hSc : S.card = 2 := (Finset.mem_powersetCard.mp hS).2
        rw [Finset.card_image_of_injOn]
        · rw [Finset.card_powerset, hSc]; norm_num
        · intro T₁ hT₁ T₂ hT₂ heq
          ext i
          have hi := congrFun heq i
          simp only [vecE8Type1] at hi
          by_cases hiS : i ∈ S
          · simp only [hiS, ↓reduceIte] at hi
            constructor <;> intro hm <;> by_contra hnm <;> simp_all
          · exact ⟨fun h ↦ absurd ((Finset.mem_powerset.mp hT₁) h) hiS,
              fun h ↦ absurd ((Finset.mem_powerset.mp hT₂) h) hiS⟩
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin]
      decide
    · intro S₁ _ S₂ _ hne
      change Disjoint (S₁.powerset.image (vecE8Type1 S₁)) (S₂.powerset.image (vecE8Type1 S₂))
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rw [Finset.mem_image] at hv1 hv2
      rcases hv1 with ⟨T₁, _, rfl⟩
      rcases hv2 with ⟨T₂, _, heq⟩
      apply hne
      ext i
      have hi := congrFun heq i
      simp only [vecE8Type1] at hi
      constructor <;> intro hm <;> by_contra hnm <;>
        simp [hm, hnm] at hi <;> split_ifs at hi <;> omega
  unfold e8Type1Finset
  rw [Finset.card_image_of_injOn]
  · rw [Finset.card_attach, hcard_int]
  · intro ⟨v, _⟩ _ ⟨w, _⟩ _ heq
    have hvec := vecOfIntScaled_injective (by positivity : (1 / Real.sqrt 2) ≠ 0)
      (congrArg Subtype.val heq)
    exact Subtype.ext hvec

private lemma e8Type2Finset_card : e8Type2Finset.card = 128 := by
  classical
  unfold e8Type2Finset
  rw [Finset.card_image_of_injOn]
  · rw [Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ 0),
      Finset.card_univ, Fintype.card_fin]
    norm_num
  · intro T₁' hT₁' T₂' hT₂' heq
    have h0₁ : 0 ∉ T₁' := fun h ↦ (Finset.mem_erase.mp ((Finset.mem_powerset.mp hT₁') h)).1 rfl
    have h0₂ : 0 ∉ T₂' := fun h ↦ (Finset.mem_erase.mp ((Finset.mem_powerset.mp hT₂') h)).1 rfl
    have hvec := vecOfIntScaled_injective (by positivity : (1 / (2 * Real.sqrt 2)) ≠ 0)
      (congrArg Subtype.val heq)
    have hset : (if Even T₁'.card then T₁' else insert 0 T₁') =
        (if Even T₂'.card then T₂' else insert 0 T₂') := by
      ext i
      have hi := congrFun hvec i
      simp only [vecE8Type2] at hi
      by_cases hm1 : i ∈ (if Even T₁'.card then T₁' else insert 0 T₁') <;>
        by_cases hm2 : i ∈ (if Even T₂'.card then T₂' else insert 0 T₂') <;>
        simp [hm1, hm2] at hi ⊢
    have her := congrArg (fun s ↦ s.erase 0) hset
    by_cases he1 : Even T₁'.card <;> by_cases he2 : Even T₂'.card <;>
      simp only [he1, he2, ↓reduceIte, Finset.erase_insert h0₁, Finset.erase_insert h0₂,
        Finset.erase_eq_of_notMem h0₁, Finset.erase_eq_of_notMem h0₂] at her ⊢ <;>
      exact her

private lemma disjoint_e8Type1_e8Type2 : Disjoint e8Type1Finset e8Type2Finset := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  have h1 : x ∈ e8Type1Set := coe_e8Type1Finset ▸ Finset.mem_coe.mpr hx1
  have h2 : x ∈ e8Type2Set := coe_e8Type2Finset ▸ Finset.mem_coe.mpr hx2
  have hlt : (Finset.univ.filter fun i : Fin 8 ↦ (x : R8) i ≠ 0).card = 8 := by
    have hall : (Finset.univ.filter fun i : Fin 8 ↦ (x : R8) i ≠ 0) = Finset.univ := by
      ext i
      rw [Finset.mem_filter]
      refine ⟨fun _ ↦ Finset.mem_univ i, fun _ ↦ ⟨Finset.mem_univ i, ?_⟩⟩
      have hpos : 0 < 1 / (2 * Real.sqrt 2) := by positivity
      rcases h2.1 i with h | h <;> rw [h]
      · exact hpos.ne'
      · exact (neg_lt_zero.mpr hpos).ne
    rw [hall, Finset.card_univ, Fintype.card_fin]
  have h1c := h1.1
  omega

/-- Finiteness of `e8RootSet`. -/
theorem e8RootSet_finite : e8RootSet.Finite := by
  rw [e8RootSet_def, ← coe_e8Type1Finset, ← coe_e8Type2Finset, ← Finset.coe_union]
  exact Finset.finite_toSet _

/-- Cardinality of `e8RootSet` equals `240`. -/
theorem e8RootSet_card : e8RootSet_finite.toFinset.card = 240 := by
  have heq : e8RootSet_finite.toFinset = e8Type1Finset ∪ e8Type2Finset := by
    ext x
    rw [Set.Finite.mem_toFinset, mem_e8RootSet_iff, Finset.mem_union,
      ← Finset.mem_coe, coe_e8Type1Finset, ← Finset.mem_coe, coe_e8Type2Finset]
  rw [heq, Finset.card_union_of_disjoint disjoint_e8Type1_e8Type2,
    e8Type1Finset_card, e8Type2Finset_card]

/-- Explicit enumeration `omega240 : Fin 240 → UnitSphere 7` of $\overline{\omega}_{240}$
(`main.tex:470`). -/
def omega240 : Fin 240 → UnitSphere 7 :=
  fun i ↦ ((e8RootSet_finite.toFinset.equivFinOfCardEq e8RootSet_card).symm i).1

/-- Definitional unfolding of `omega240`. -/
theorem omega240_def :
    omega240 = fun i ↦ ((e8RootSet_finite.toFinset.equivFinOfCardEq e8RootSet_card).symm i).1 :=
  by rfl

/-- Injectivity of `omega240` (`240` distinct vectors on `S^7`). -/
theorem omega240_injective : Function.Injective omega240 := by
  intro i j hij
  rw [omega240_def] at hij
  exact (e8RootSet_finite.toFinset.equivFinOfCardEq e8RootSet_card).symm.injective
    (Subtype.ext hij)

/-- The range of `omega240` is `e8RootSet`. -/
@[simp, grind =]
theorem range_omega240 : Set.range omega240 = e8RootSet := by
  ext x
  simp only [Set.mem_range, omega240_def]
  constructor
  · rintro ⟨i, rfl⟩
    exact e8RootSet_finite.mem_toFinset.mp
      ((e8RootSet_finite.toFinset.equivFinOfCardEq e8RootSet_card).symm i).2
  · intro hx
    refine ⟨(e8RootSet_finite.toFinset.equivFinOfCardEq e8RootSet_card)
      ⟨x, e8RootSet_finite.mem_toFinset.mpr hx⟩, ?_⟩
    simp

/-! #### 1B. The $2_{41}$ Polytope $\overline{\omega}_{2160}$ -/

/-- Type I vectors of the $2_{41}$ polytope (`1120` points): four zero coordinates and four
coordinates `± 1/2` (`main.tex:474`). -/
def polytope241TypeI : Set (UnitSphere 7) :=
  {x : UnitSphere 7 |
    (Finset.univ.filter fun i : Fin 8 ↦ (x : EuclideanSpace ℝ (Fin 8)) i ≠ 0).card = 4 ∧
      ∀ i : Fin 8,
        (x : EuclideanSpace ℝ (Fin 8)) i = 0 ∨
          (x : EuclideanSpace ℝ (Fin 8)) i = 1 / 2 ∨
          (x : EuclideanSpace ℝ (Fin 8)) i = -(1 / 2)}

/-- Definitional unfolding of `polytope241TypeI`. -/
theorem polytope241TypeI_def :
    polytope241TypeI =
      {x : UnitSphere 7 |
        (Finset.univ.filter fun i : Fin 8 ↦ (x : EuclideanSpace ℝ (Fin 8)) i ≠ 0).card = 4 ∧
          ∀ i : Fin 8,
            (x : EuclideanSpace ℝ (Fin 8)) i = 0 ∨
              (x : EuclideanSpace ℝ (Fin 8)) i = 1 / 2 ∨
              (x : EuclideanSpace ℝ (Fin 8)) i = -(1 / 2)} := by rfl

/-- Membership characterization for `polytope241TypeI`. -/
@[simp, grind =]
theorem mem_polytope241TypeI_iff (x : UnitSphere 7) :
    x ∈ polytope241TypeI ↔
      (Finset.univ.filter fun i : Fin 8 ↦ (x : EuclideanSpace ℝ (Fin 8)) i ≠ 0).card = 4 ∧
        ∀ i : Fin 8,
          (x : EuclideanSpace ℝ (Fin 8)) i = 0 ∨
            (x : EuclideanSpace ℝ (Fin 8)) i = 1 / 2 ∨
            (x : EuclideanSpace ℝ (Fin 8)) i = -(1 / 2) := by rfl

/-- Type II vectors of the $2_{41}$ polytope (`16` points): seven zero coordinates and one
coordinate `± 1` (`main.tex:474`). -/
def polytope241TypeII : Set (UnitSphere 7) :=
  {x : UnitSphere 7 |
    (Finset.univ.filter fun i : Fin 8 ↦ (x : EuclideanSpace ℝ (Fin 8)) i ≠ 0).card = 1 ∧
      ∀ i : Fin 8,
        (x : EuclideanSpace ℝ (Fin 8)) i = 0 ∨
          (x : EuclideanSpace ℝ (Fin 8)) i = 1 ∨
          (x : EuclideanSpace ℝ (Fin 8)) i = -1}

/-- Definitional unfolding of `polytope241TypeII`. -/
theorem polytope241TypeII_def :
    polytope241TypeII =
      {x : UnitSphere 7 |
        (Finset.univ.filter fun i : Fin 8 ↦ (x : EuclideanSpace ℝ (Fin 8)) i ≠ 0).card = 1 ∧
          ∀ i : Fin 8,
            (x : EuclideanSpace ℝ (Fin 8)) i = 0 ∨
              (x : EuclideanSpace ℝ (Fin 8)) i = 1 ∨
              (x : EuclideanSpace ℝ (Fin 8)) i = -1} := by rfl

/-- Membership characterization for `polytope241TypeII`. -/
@[simp, grind =]
theorem mem_polytope241TypeII_iff (x : UnitSphere 7) :
    x ∈ polytope241TypeII ↔
      (Finset.univ.filter fun i : Fin 8 ↦ (x : EuclideanSpace ℝ (Fin 8)) i ≠ 0).card = 1 ∧
        ∀ i : Fin 8,
          (x : EuclideanSpace ℝ (Fin 8)) i = 0 ∨
            (x : EuclideanSpace ℝ (Fin 8)) i = 1 ∨
            (x : EuclideanSpace ℝ (Fin 8)) i = -1 := by rfl

/-- Type III vectors of the $2_{41}$ polytope (`1024` points): seven coordinates `± 1/4`, one
coordinate `± 3/4`, and an odd number of negative coordinates (`main.tex:474`). -/
def polytope241TypeIII : Set (UnitSphere 7) :=
  {x : UnitSphere 7 |
    (Finset.univ.filter fun i : Fin 8 ↦ |(x : EuclideanSpace ℝ (Fin 8)) i| = 3 / 4).card = 1 ∧
      (∀ i : Fin 8,
        |(x : EuclideanSpace ℝ (Fin 8)) i| = 1 / 4 ∨
          |(x : EuclideanSpace ℝ (Fin 8)) i| = 3 / 4) ∧
      Odd (Finset.univ.filter fun i : Fin 8 ↦ (x : EuclideanSpace ℝ (Fin 8)) i < 0).card}

/-- Definitional unfolding of `polytope241TypeIII`. -/
theorem polytope241TypeIII_def :
    polytope241TypeIII =
      {x : UnitSphere 7 |
        (Finset.univ.filter
            fun i : Fin 8 ↦ |(x : EuclideanSpace ℝ (Fin 8)) i| = 3 / 4).card = 1 ∧
          (∀ i : Fin 8,
            |(x : EuclideanSpace ℝ (Fin 8)) i| = 1 / 4 ∨
              |(x : EuclideanSpace ℝ (Fin 8)) i| = 3 / 4) ∧
          Odd (Finset.univ.filter
            fun i : Fin 8 ↦ (x : EuclideanSpace ℝ (Fin 8)) i < 0).card} := by rfl

/-- Membership characterization for `polytope241TypeIII`. -/
@[simp, grind =]
theorem mem_polytope241TypeIII_iff (x : UnitSphere 7) :
    x ∈ polytope241TypeIII ↔
      (Finset.univ.filter fun i : Fin 8 ↦ |(x : EuclideanSpace ℝ (Fin 8)) i| = 3 / 4).card = 1 ∧
        (∀ i : Fin 8,
          |(x : EuclideanSpace ℝ (Fin 8)) i| = 1 / 4 ∨
            |(x : EuclideanSpace ℝ (Fin 8)) i| = 3 / 4) ∧
        Odd (Finset.univ.filter fun i : Fin 8 ↦ (x : EuclideanSpace ℝ (Fin 8)) i < 0).card := by
  rfl

/-- **The $2_{41}$ polytope** $\overline{\omega}_{2160} \subset S^7$ (`main.tex:474`). -/
def polytope241Set : Set (UnitSphere 7) :=
  polytope241TypeI ∪ polytope241TypeII ∪ polytope241TypeIII

/-- Definitional unfolding of `polytope241Set`. -/
theorem polytope241Set_def :
    polytope241Set = (polytope241TypeI ∪ polytope241TypeII ∪ polytope241TypeIII) := by rfl

/-- Membership characterization for `polytope241Set`. -/
@[simp, grind =]
theorem mem_polytope241Set_iff (x : UnitSphere 7) :
    x ∈ polytope241Set ↔
      x ∈ polytope241TypeI ∨ x ∈ polytope241TypeII ∨ x ∈ polytope241TypeIII := by
  simp only [polytope241Set_def, Set.mem_union, or_assoc]

/-- Scaled integer Type I vector (`±2` on `S`, negative on `T`). -/
def vec241I (S T : Finset (Fin 8)) (i : Fin 8) : ℤ :=
  if i ∈ S then (if i ∈ T then -2 else 2) else 0

/-- Coordinate evaluation of `vec241I`. -/
@[simp, grind =]
theorem vec241I_apply (S T : Finset (Fin 8)) (i : Fin 8) :
    vec241I S T i = if i ∈ S then (if i ∈ T then -2 else 2) else 0 := by rfl

/-- Scaled integer Type II vector (`±4` at coordinate `k`, `0` elsewhere). -/
def vec241II (k : Fin 8) (neg : Bool) (i : Fin 8) : ℤ :=
  if i = k then (if neg then -4 else 4) else 0

/-- Coordinate evaluation of `vec241II`. -/
@[simp, grind =]
theorem vec241II_apply (k : Fin 8) (neg : Bool) (i : Fin 8) :
    vec241II k neg i = if i = k then (if neg then -4 else 4) else 0 := by rfl

/-- Scaled integer Type III vector (`±3` at coordinate `k`, `±1` elsewhere, odd count of minus
signs determined by `T' ⊆ univ.erase k`). -/
def vec241III (k : Fin 8) (T' : Finset (Fin 8)) (i : Fin 8) : ℤ :=
  (if i = k then 3 else 1) * (if i ∈ (if Even T'.card then insert k T' else T') then -1 else 1)

/-- Coordinate evaluation of `vec241III`. -/
@[simp, grind =]
theorem vec241III_apply (k : Fin 8) (T' : Finset (Fin 8)) (i : Fin 8) :
    vec241III k T' i =
      (if i = k then 3 else 1) *
        (if i ∈ (if Even T'.card then insert k T' else T') then -1 else 1) := by rfl

private lemma typeIIntSet_finite :
    ({v : Fin 8 → ℤ | ∃ S : Finset (Fin 8), S.card = 4 ∧ ∃ T ⊆ S, vec241I S T = v}).Finite :=
  (Set.finite_range fun p : Finset (Fin 8) × Finset (Fin 8) ↦ vec241I p.1 p.2).subset
    fun _ ⟨S, _, T, _, h⟩ ↦ ⟨(S, T), h⟩

private lemma typeIIIntSet_finite :
    ({v : Fin 8 → ℤ | ∃ (k : Fin 8) (neg : Bool), vec241II k neg = v}).Finite :=
  (Set.finite_range fun p : Fin 8 × Bool ↦ vec241II p.1 p.2).subset
    fun _ ⟨k, neg, h⟩ ↦ ⟨(k, neg), h⟩

private lemma typeIIIIntSet_finite :
    ({v : Fin 8 → ℤ |
      ∃ (k : Fin 8) (T' : Finset (Fin 8)), k ∉ T' ∧ vec241III k T' = v}).Finite :=
  (Set.finite_range fun p : Fin 8 × Finset (Fin 8) ↦ vec241III p.1 p.2).subset
    fun _ ⟨k, T', _, h⟩ ↦ ⟨(k, T'), h⟩

/-- Finset of the `1120` scaled Type I integer vectors of the $2_{41}$ polytope. -/
def typeIIntFinset : Finset (Fin 8 → ℤ) := typeIIntSet_finite.toFinset

/-- Finset of the `16` scaled Type II integer vectors of the $2_{41}$ polytope. -/
def typeIIIntFinset : Finset (Fin 8 → ℤ) := typeIIIntSet_finite.toFinset

/-- Finset of the `1024` scaled Type III integer vectors of the $2_{41}$ polytope. -/
def typeIIIIntFinset : Finset (Fin 8 → ℤ) := typeIIIIntSet_finite.toFinset

/-- Finset of all `2160` scaled integer vectors of the $2_{41}$ polytope. -/
def polytope241IntFinset : Finset (Fin 8 → ℤ) :=
  typeIIntFinset ∪ typeIIIntFinset ∪ typeIIIIntFinset

/-- Membership characterization for `typeIIntFinset`. -/
@[simp, grind =]
theorem mem_typeIIntFinset_iff (v : Fin 8 → ℤ) :
    v ∈ typeIIntFinset ↔ ∃ S : Finset (Fin 8), S.card = 4 ∧ ∃ T ⊆ S, vec241I S T = v := by
  exact typeIIntSet_finite.mem_toFinset

/-- Membership characterization for `typeIIIntFinset`. -/
@[simp, grind =]
theorem mem_typeIIIntFinset_iff (v : Fin 8 → ℤ) :
    v ∈ typeIIIntFinset ↔ ∃ (k : Fin 8) (neg : Bool), vec241II k neg = v := by
  exact typeIIIntSet_finite.mem_toFinset

/-- Membership characterization for `typeIIIIntFinset`. -/
@[simp, grind =]
theorem mem_typeIIIIntFinset_iff (v : Fin 8 → ℤ) :
    v ∈ typeIIIIntFinset ↔
      ∃ (k : Fin 8) (T' : Finset (Fin 8)), k ∉ T' ∧ vec241III k T' = v := by
  exact typeIIIIntSet_finite.mem_toFinset

/-- Membership characterization for `polytope241IntFinset`. -/
@[simp, grind =]
theorem mem_polytope241IntFinset_iff (v : Fin 8 → ℤ) :
    v ∈ polytope241IntFinset ↔
      v ∈ typeIIntFinset ∨ v ∈ typeIIIntFinset ∨ v ∈ typeIIIIntFinset := by
  simp only [polytope241IntFinset, Finset.mem_union, or_assoc]

/-- Definitional unfolding of `polytope241IntFinset`. -/
theorem polytope241IntFinset_def :
    polytope241IntFinset = typeIIntFinset ∪ typeIIIntFinset ∪ typeIIIIntFinset := by rfl

private lemma intDot8_vec241I {S T : Finset (Fin 8)} (hS : S.card = 4) :
    intDot8 (vec241I S T) (vec241I S T) = 16 := by
  have hsq : ∀ i : Fin 8,
      vec241I S T i * vec241I S T i = if i ∈ S then (4 : ℤ) else 0 := by
    intro i; simp only [vec241I_apply]; split_ifs <;> norm_num
  have hsum : ∑ i : Fin 8, (if i ∈ S then (4 : ℤ) else 0) = 4 * (S.card : ℤ) := by
    have h4 : ∀ i : Fin 8,
        (if i ∈ S then (4 : ℤ) else 0) = 4 * (if i ∈ S then (1 : ℤ) else 0) := by
      intro i; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun i _ ↦ h4 i, ← Finset.mul_sum, Finset.sum_boole,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [intDot8_def, Finset.sum_congr rfl fun i _ ↦ hsq i, hsum, hS]; norm_num

private lemma intDot8_vec241II (k : Fin 8) (neg : Bool) :
    intDot8 (vec241II k neg) (vec241II k neg) = 16 := by
  have hsq : ∀ i : Fin 8,
      vec241II k neg i * vec241II k neg i = if i = k then (16 : ℤ) else 0 := by
    intro i; simp only [vec241II_apply]; split_ifs <;> norm_num
  rw [intDot8_def, Finset.sum_congr rfl fun i _ ↦ hsq i]; simp

private lemma intDot8_vec241III (k : Fin 8) (T' : Finset (Fin 8)) :
    intDot8 (vec241III k T') (vec241III k T') = 16 := by
  have hsq : ∀ i : Fin 8,
      vec241III k T' i * vec241III k T' i = 1 + if i = k then (8 : ℤ) else 0 := by
    intro i; simp only [vec241III_apply]; split_ifs <;> norm_num
  rw [intDot8_def, Finset.sum_congr rfl fun i _ ↦ hsq i, Finset.sum_add_distrib]; simp

/-- Every vector in `polytope241IntFinset` has integer squared norm `16`. -/
theorem mem_polytope241IntFinset_norm {v : Fin 8 → ℤ} (hv : v ∈ polytope241IntFinset) :
    intDot8 v v = 16 := by
  rw [mem_polytope241IntFinset_iff] at hv
  rcases hv with hv1 | hv2 | hv3
  · rcases (mem_typeIIntFinset_iff v).mp hv1 with ⟨S, hS, T, _, rfl⟩
    exact intDot8_vec241I hS
  · rcases (mem_typeIIIntFinset_iff v).mp hv2 with ⟨k, neg, rfl⟩
    exact intDot8_vec241II k neg
  · rcases (mem_typeIIIIntFinset_iff v).mp hv3 with ⟨k, T', _, rfl⟩
    exact intDot8_vec241III k T'

/-- Embed a squared-norm-`16` integer vector `v : Fin 8 → ℤ` onto `UnitSphere 7` via `1/4`. -/
def poly241ToSphere (v : Fin 8 → ℤ) (hv : intDot8 v v = 16) : UnitSphere 7 :=
  ⟨vecOfIntScaled (1 / 4) v, mem_sphere_of_vecOfIntScaled (by rw [hv]; norm_num)⟩

/-- Coercion of `poly241ToSphere` to `EuclideanSpace ℝ (Fin 8)`. -/
@[simp, grind =]
theorem poly241ToSphere_coe (v : Fin 8 → ℤ) (hv : intDot8 v v = 16) :
    (poly241ToSphere v hv : EuclideanSpace ℝ (Fin 8)) = vecOfIntScaled (1 / 4) v := by rfl

private lemma mem_typeI_of_mem_typeIIntFinset {v : Fin 8 → ℤ} (hv : v ∈ typeIIntFinset)
    (hnorm : intDot8 v v = 16) : poly241ToSphere v hnorm ∈ polytope241TypeI := by
  rcases (mem_typeIIntFinset_iff v).mp hv with ⟨S, hS, T, _, rfl⟩
  rw [mem_polytope241TypeI_iff]
  refine ⟨?_, fun i ↦ ?_⟩
  · convert hS using 2
    ext i
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, poly241ToSphere_coe, vecOfIntScaled_apply, vec241I_apply]
    by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;> simp [hiS, hiT]
  · simp only [poly241ToSphere_coe, vecOfIntScaled_apply, vec241I_apply]
    split_ifs <;> [right; right; left] <;> norm_num

private lemma mem_typeII_of_mem_typeIIIntFinset {v : Fin 8 → ℤ} (hv : v ∈ typeIIIntFinset)
    (hnorm : intDot8 v v = 16) : poly241ToSphere v hnorm ∈ polytope241TypeII := by
  rcases (mem_typeIIIntFinset_iff v).mp hv with ⟨k, neg, rfl⟩
  rw [mem_polytope241TypeII_iff]
  refine ⟨?_, fun i ↦ ?_⟩
  · have hflt : (Finset.univ.filter fun i : Fin 8 ↦
        (poly241ToSphere _ hnorm : R8) i ≠ 0) = {k} := by
      ext i
      rw [Finset.mem_filter, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and, poly241ToSphere_coe, vecOfIntScaled_apply,
        vec241II_apply]
      by_cases hik : i = k <;> by_cases hneg : neg = true <;> simp [hik, hneg]
    rw [hflt, Finset.card_singleton]
  · simp only [poly241ToSphere_coe, vecOfIntScaled_apply, vec241II_apply]
    split_ifs <;> [right; right; left] <;> norm_num

private lemma mem_typeIII_of_mem_typeIIIIntFinset {v : Fin 8 → ℤ} (hv : v ∈ typeIIIIntFinset)
    (hnorm : intDot8 v v = 16) : poly241ToSphere v hnorm ∈ polytope241TypeIII := by
  rcases (mem_typeIIIIntFinset_iff v).mp hv with ⟨k, T', hk_not, rfl⟩
  rw [mem_polytope241TypeIII_iff]
  refine ⟨?_, fun i ↦ ?_, ?_⟩
  · have hflt : (Finset.univ.filter fun i : Fin 8 ↦
        |(poly241ToSphere _ hnorm : R8) i| = 3 / 4) = {k} := by
      ext i
      rw [Finset.mem_filter, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and, poly241ToSphere_coe, vecOfIntScaled_apply,
        vec241III_apply]
      by_cases hik : i = k
      · subst hik
        by_cases hm : i ∈ (if Even T'.card then insert i T' else T') <;>
          simp [hm] <;> norm_num
      · by_cases hm : i ∈ (if Even T'.card then insert k T' else T') <;>
          simp [hik, hm] <;> norm_num
    rw [hflt, Finset.card_singleton]
  · simp only [poly241ToSphere_coe, vecOfIntScaled_apply, vec241III_apply]
    by_cases hik : i = k
    · right; subst hik
      by_cases hm : i ∈ (if Even T'.card then insert i T' else T') <;> simp [hm] <;> norm_num
    · left
      by_cases hm : i ∈ (if Even T'.card then insert k T' else T') <;> simp [hik, hm]
  · have hflt : (Finset.univ.filter fun i : Fin 8 ↦
        (poly241ToSphere _ hnorm : R8) i < 0) = if Even T'.card then insert k T' else T' := by
      ext i
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, poly241ToSphere_coe, vecOfIntScaled_apply,
        vec241III_apply]
      by_cases hik : i = k
      · subst hik
        by_cases hm : i ∈ (if Even T'.card then insert i T' else T') <;> simp [hm]
      · by_cases hm : i ∈ (if Even T'.card then insert k T' else T') <;> simp [hik, hm]
    rw [hflt]
    split_ifs with he
    · rw [Finset.card_insert_of_notMem hk_not]
      rcases he with ⟨m, hm⟩
      exact ⟨m, by omega⟩
    · exact Nat.not_even_iff_odd.mp he

private lemma exists_typeI_of_mem {x : UnitSphere 7} (hx : x ∈ polytope241TypeI) :
    ∃ v ∈ typeIIntFinset, (x : R8) = vecOfIntScaled (1 / 4) v := by
  classical
  rw [mem_polytope241TypeI_iff] at hx
  let S := Finset.univ.filter fun i : Fin 8 ↦ (x : R8) i ≠ 0
  let T := S.filter fun i : Fin 8 ↦ (x : R8) i = -(1 / 2)
  refine ⟨vec241I S T, (mem_typeIIntFinset_iff _).mpr ⟨S, hx.1, T, Finset.filter_subset _ S, rfl⟩,
    ?_⟩
  ext i
  simp only [vecOfIntScaled_apply, vec241I_apply]
  by_cases hiS : i ∈ S
  · have hne : (x : R8) i ≠ 0 := (Finset.mem_filter.mp hiS).2
    rcases hx.2 i with h0 | h1 | h2
    · exact absurd h0 hne
    · have hiT : i ∉ T := fun hm ↦ by
        have := (Finset.mem_filter.mp hm).2; linarith
      simp [hiS, hiT, h1]; norm_num
    · have hiT : i ∈ T := Finset.mem_filter.mpr ⟨hiS, h2⟩
      simp [hiS, hiT, h2]; norm_num
  · have h0 : (x : R8) i = 0 := by
      by_contra hne
      exact hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    simp [hiS, h0]

private lemma exists_typeII_of_mem {x : UnitSphere 7} (hx : x ∈ polytope241TypeII) :
    ∃ v ∈ typeIIIntFinset, (x : R8) = vecOfIntScaled (1 / 4) v := by
  classical
  rw [mem_polytope241TypeII_iff] at hx
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (by rw [hx.1]; norm_num)
  have hsingle : (Finset.univ.filter fun i : Fin 8 ↦ (x : R8) i ≠ 0) = {k} :=
    Finset.card_eq_one.mp hx.1 |> fun ⟨a, ha⟩ ↦ by
      rw [ha] at hk ⊢; rw [Finset.mem_singleton.mp hk]
  have hother : ∀ i ≠ k, (x : R8) i = 0 := fun i hik ↦ by
    by_contra hne0
    have hm : i ∈ ({k} : Finset (Fin 8)) :=
      hsingle ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne0⟩
    exact hik (Finset.mem_singleton.mp hm)
  have hkne : (x : R8) k ≠ 0 := (Finset.mem_filter.mp hk).2
  rcases hx.2 k with h0 | h1 | hneg1
  · exact absurd h0 hkne
  · refine ⟨vec241II k false, (mem_typeIIIntFinset_iff _).mpr ⟨k, false, rfl⟩, ?_⟩
    ext i
    simp only [vecOfIntScaled_apply, vec241II_apply]
    by_cases hik : i = k
    · subst hik; simp [h1]
    · simp [hik, hother i hik]
  · refine ⟨vec241II k true, (mem_typeIIIntFinset_iff _).mpr ⟨k, true, rfl⟩, ?_⟩
    ext i
    simp only [vecOfIntScaled_apply, vec241II_apply]
    by_cases hik : i = k
    · subst hik; simp [hneg1]
    · simp [hik, hother i hik]

private lemma exists_typeIII_of_mem {x : UnitSphere 7} (hx : x ∈ polytope241TypeIII) :
    ∃ v ∈ typeIIIIntFinset, (x : R8) = vecOfIntScaled (1 / 4) v := by
  classical
  rw [mem_polytope241TypeIII_iff] at hx
  obtain ⟨hcard3, habs, hodd⟩ := hx
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (by rw [hcard3]; norm_num)
  have hsingle : (Finset.univ.filter fun i : Fin 8 ↦ |(x : R8) i| = 3 / 4) = {k} :=
    Finset.card_eq_one.mp hcard3 |> fun ⟨a, ha⟩ ↦ by
      rw [ha] at hk ⊢; rw [Finset.mem_singleton.mp hk]
  let T := Finset.univ.filter fun i : Fin 8 ↦ (x : R8) i < 0
  let T' := T.erase k
  change Odd T.card at hodd
  have hTeq : (if Even T'.card then insert k T' else T') = T := by
    by_cases hmem : k ∈ T
    · have he : Even T'.card := by
        have hc : T.card = T'.card + 1 := (Finset.card_erase_add_one hmem).symm
        rcases hodd with ⟨m, hm⟩
        exact ⟨m, by omega⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd he h, Finset.insert_erase hmem]
    · have ho : ¬ Even T'.card := by
        dsimp only [T']
        rw [Finset.erase_eq_of_notMem hmem, Nat.not_even_iff_odd]
        exact hodd
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h ho]
      dsimp only [T']
      exact Finset.erase_eq_of_notMem hmem
  refine ⟨vec241III k T', (mem_typeIIIIntFinset_iff _).mpr ⟨k, T', Finset.notMem_erase k T, rfl⟩,
    ?_⟩
  ext i
  simp only [vecOfIntScaled_apply, vec241III_apply, hTeq]
  have hmag : |(x : R8) i| = if i = k then 3 / 4 else 1 / 4 := by
    by_cases hik : i = k
    · subst hik; simpa [Finset.mem_filter] using (Finset.mem_filter.mp hk).2
    · have hnot : |(x : R8) i| ≠ 3 / 4 := fun h3 ↦ by
        have hm : i ∈ ({k} : Finset (Fin 8)) :=
          hsingle ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, h3⟩
        exact hik (Finset.mem_singleton.mp hm)
      simpa [hik] using (habs i).resolve_right hnot
  have hsign : (x : R8) i < 0 ↔ i ∈ T := by simp [T, Finset.mem_filter]
  by_cases hik : i = k
  · subst hik
    have hmag' : |(x : R8) i| = 3 / 4 := by simpa using hmag
    by_cases hiT : i ∈ T
    · have hlt := hsign.mpr hiT
      rw [abs_of_neg hlt] at hmag'
      simp [hiT]; linarith
    · have hge : ¬ (x : R8) i < 0 := fun h ↦ hiT (hsign.mp h)
      push Not at hge
      rw [abs_of_nonneg hge] at hmag'
      simp [hiT]; linarith
  · have hmag' : |(x : R8) i| = 1 / 4 := by simpa [hik] using hmag
    by_cases hiT : i ∈ T
    · have hlt := hsign.mpr hiT
      rw [abs_of_neg hlt] at hmag'
      simp [hik, hiT]; linarith
    · have hge : ¬ (x : R8) i < 0 := fun h ↦ hiT (hsign.mp h)
      push Not at hge
      rw [abs_of_nonneg hge] at hmag'
      simp [hik, hiT]; linarith

/-- Explicit `biUnion` equality for `typeIIntFinset`. -/
theorem typeIIntFinset_eq_biUnion :
    typeIIntFinset =
      ((Finset.univ : Finset (Finset (Fin 8))).filter fun S ↦ S.card = 4).biUnion fun S ↦
        S.powerset.image (vec241I S) := by
  ext v
  rw [mem_typeIIntFinset_iff]
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_powerset]

/-- Explicit `biUnion` equality for `typeIIIntFinset`. -/
theorem typeIIIntFinset_eq_biUnion :
    typeIIIntFinset =
      (Finset.univ : Finset (Fin 8)).biUnion fun k ↦
        ({false, true} : Finset Bool).image (vec241II k) := by
  ext v
  rw [mem_typeIIIntFinset_iff]
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨k, neg, h⟩ ↦ ⟨k, neg, by cases neg <;> simp, h⟩,
    fun ⟨k, neg, _, h⟩ ↦ ⟨k, neg, h⟩⟩

/-- Explicit `biUnion` equality for `typeIIIIntFinset`. -/
theorem typeIIIIntFinset_eq_biUnion :
    typeIIIIntFinset =
      (Finset.univ : Finset (Fin 8)).biUnion fun k ↦
        ((Finset.univ : Finset (Fin 8)).erase k).powerset.image (vec241III k) := by
  ext v
  rw [mem_typeIIIIntFinset_iff]
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_powerset, Finset.subset_erase, Finset.subset_univ]

/-- Cardinality of `typeIIntFinset` is `1120`. -/
theorem typeIIntFinset_card : typeIIntFinset.card = 1120 := by
  rw [typeIIntFinset_eq_biUnion, Finset.card_biUnion]
  · have hterm : ∀ S ∈ (Finset.univ : Finset (Finset (Fin 8))).filter (fun S ↦ S.card = 4),
        (S.powerset.image (vec241I S)).card = 16 := by
      intro S hS
      have hSc : S.card = 4 := (Finset.mem_filter.mp hS).2
      rw [Finset.card_image_of_injOn]
      · rw [Finset.card_powerset, hSc]; norm_num
      · intro T₁ hT₁ T₂ hT₂ heq
        ext i
        have hi := congrFun heq i
        simp only [vec241I_apply] at hi
        by_cases hiS : i ∈ S
        · simp only [hiS, ↓reduceIte] at hi
          constructor <;> intro hm <;> by_contra hnm <;> simp_all
        · exact ⟨fun h ↦ absurd ((Finset.mem_powerset.mp hT₁) h) hiS,
            fun h ↦ absurd ((Finset.mem_powerset.mp hT₂) h) hiS⟩
    have hfil : ((Finset.univ : Finset (Finset (Fin 8))).filter fun S ↦ S.card = 4) =
        (Finset.univ : Finset (Fin 8)).powersetCard 4 := by
      ext S; simp [Finset.mem_powersetCard]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hfil, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
    decide
  · intro S₁ _ S₂ _ hne
    change Disjoint (S₁.powerset.image (vec241I S₁)) (S₂.powerset.image (vec241I S₂))
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [Finset.mem_image] at hv1 hv2
    rcases hv1 with ⟨T₁, _, rfl⟩
    rcases hv2 with ⟨T₂, _, heq⟩
    apply hne
    ext i
    have hi := congrFun heq i
    simp only [vec241I_apply] at hi
    constructor <;> intro hm <;> by_contra hnm <;>
      simp [hm, hnm] at hi <;> split_ifs at hi <;> omega

/-- Cardinality of `typeIIIntFinset` is `16`. -/
theorem typeIIIntFinset_card : typeIIIntFinset.card = 16 := by
  rw [typeIIIntFinset_eq_biUnion, Finset.card_biUnion]
  · have hterm : ∀ k ∈ (Finset.univ : Finset (Fin 8)),
        (({false, true} : Finset Bool).image (vec241II k)).card = 2 := by
      intro k _
      rw [Finset.card_image_of_injOn]
      · decide
      · intro b₁ _ b₂ _ heq
        have hk := congrFun heq k
        simp only [vec241II_apply, ↓reduceIte] at hk
        cases b₁ <;> cases b₂ <;> simp_all
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  · intro k₁ _ k₂ _ hne
    change Disjoint
      (({false, true} : Finset Bool).image (vec241II k₁))
      (({false, true} : Finset Bool).image (vec241II k₂))
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [Finset.mem_image] at hv1 hv2
    rcases hv1 with ⟨b₁, _, rfl⟩
    rcases hv2 with ⟨b₂, _, heq⟩
    have hk := congrFun heq k₁
    simp only [vec241II_apply, hne, ↓reduceIte] at hk
    cases b₁ <;> simp at hk

/-- Cardinality of `typeIIIIntFinset` is `1024`. -/
theorem typeIIIIntFinset_card : typeIIIIntFinset.card = 1024 := by
  rw [typeIIIIntFinset_eq_biUnion, Finset.card_biUnion]
  · have hterm : ∀ k ∈ (Finset.univ : Finset (Fin 8)),
        (((Finset.univ : Finset (Fin 8)).erase k).powerset.image (vec241III k)).card = 128 := by
      intro k _
      rw [Finset.card_image_of_injOn]
      · rw [Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ k),
          Finset.card_univ, Fintype.card_fin]
        norm_num
      · intro T₁' hT₁' T₂' hT₂' heq
        have hk₁ : k ∉ T₁' := fun h ↦ (Finset.mem_erase.mp ((Finset.mem_powerset.mp hT₁') h)).1 rfl
        have hk₂ : k ∉ T₂' := fun h ↦ (Finset.mem_erase.mp ((Finset.mem_powerset.mp hT₂') h)).1 rfl
        have hset : (if Even T₁'.card then insert k T₁' else T₁') =
            (if Even T₂'.card then insert k T₂' else T₂') := by
          ext i
          have hi := congrFun heq i
          simp only [vec241III_apply] at hi
          by_cases hm1 : i ∈ (if Even T₁'.card then insert k T₁' else T₁') <;>
            by_cases hm2 : i ∈ (if Even T₂'.card then insert k T₂' else T₂') <;>
            simp [hm1, hm2] at hi ⊢ <;> split_ifs at hi
        have her := congrArg (fun s ↦ s.erase k) hset
        by_cases he1 : Even T₁'.card <;> by_cases he2 : Even T₂'.card <;>
          simp only [he1, he2, ↓reduceIte, Finset.erase_insert hk₁, Finset.erase_insert hk₂,
            Finset.erase_eq_of_notMem hk₁, Finset.erase_eq_of_notMem hk₂] at her ⊢ <;>
          exact her
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  · intro k₁ _ k₂ _ hne
    change Disjoint
      (((Finset.univ : Finset (Fin 8)).erase k₁).powerset.image (vec241III k₁))
      (((Finset.univ : Finset (Fin 8)).erase k₂).powerset.image (vec241III k₂))
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [Finset.mem_image] at hv1 hv2
    rcases hv1 with ⟨T₁', _, rfl⟩
    rcases hv2 with ⟨T₂', _, heq⟩
    have hk := congrFun heq k₁
    simp only [vec241III_apply, hne, ↓reduceIte] at hk
    split_ifs at hk <;> omega

/-- `typeIIntFinset` and `typeIIIntFinset` are disjoint. -/
theorem disjoint_typeI_typeII : Disjoint typeIIntFinset typeIIIntFinset := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rcases (mem_typeIIntFinset_iff v).mp hv1 with ⟨S, _, T, _, rfl⟩
  rcases (mem_typeIIIntFinset_iff _).mp hv2 with ⟨k, b, heq⟩
  have hk := congrFun heq k
  simp only [vec241I_apply, vec241II_apply, ↓reduceIte] at hk
  split_ifs at hk <;> omega

/-- `typeIIntFinset` and `typeIIIIntFinset` are disjoint. -/
theorem disjoint_typeI_typeIII : Disjoint typeIIntFinset typeIIIIntFinset := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rcases (mem_typeIIntFinset_iff v).mp hv1 with ⟨S, _, T, _, rfl⟩
  rcases (mem_typeIIIIntFinset_iff _).mp hv2 with ⟨k, T', _, heq⟩
  have h0 := congrFun heq 0
  simp only [vec241I_apply, vec241III_apply] at h0
  split_ifs at h0 <;> omega

/-- `typeIIIntFinset` and `typeIIIIntFinset` are disjoint. -/
theorem disjoint_typeII_typeIII : Disjoint typeIIIntFinset typeIIIIntFinset := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rcases (mem_typeIIIntFinset_iff v).mp hv1 with ⟨k₁, b, rfl⟩
  rcases (mem_typeIIIIntFinset_iff _).mp hv2 with ⟨k₂, T', _, heq⟩
  have h0 := congrFun heq 0
  simp only [vec241II_apply, vec241III_apply] at h0
  split_ifs at h0 <;> omega

/-- Cardinality of `polytope241IntFinset` is `2160`. -/
theorem polytope241IntFinset_card : polytope241IntFinset.card = 2160 := by
  rw [polytope241IntFinset_def, Finset.card_union_of_disjoint
    (Finset.disjoint_union_left.mpr ⟨disjoint_typeI_typeIII, disjoint_typeII_typeIII⟩),
    Finset.card_union_of_disjoint disjoint_typeI_typeII,
    typeIIntFinset_card, typeIIIntFinset_card, typeIIIIntFinset_card]

private noncomputable def polytope241Finset : Finset (UnitSphere 7) := by
  classical
  exact polytope241IntFinset.attach.image fun v ↦
    poly241ToSphere v.1 (mem_polytope241IntFinset_norm v.2)

private lemma coe_polytope241Finset :
    (polytope241Finset : Set (UnitSphere 7)) = polytope241Set := by
  classical
  ext x
  rw [Finset.mem_coe, mem_polytope241Set_iff]
  simp only [polytope241Finset, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rcases (mem_polytope241IntFinset_iff v).mp hv with hv1 | hv2 | hv3
    · left; exact mem_typeI_of_mem_typeIIntFinset hv1 (mem_polytope241IntFinset_norm hv)
    · right; left; exact mem_typeII_of_mem_typeIIIntFinset hv2 (mem_polytope241IntFinset_norm hv)
    · right; right
      exact mem_typeIII_of_mem_typeIIIIntFinset hv3 (mem_polytope241IntFinset_norm hv)
  · rintro (hx1 | hx2 | hx3)
    · obtain ⟨v, hv, hvec⟩ := exists_typeI_of_mem hx1
      have hv_in : v ∈ polytope241IntFinset :=
        (mem_polytope241IntFinset_iff v).mpr (Or.inl hv)
      exact ⟨v, hv_in, Subtype.ext hvec.symm⟩
    · obtain ⟨v, hv, hvec⟩ := exists_typeII_of_mem hx2
      have hv_in : v ∈ polytope241IntFinset :=
        (mem_polytope241IntFinset_iff v).mpr (Or.inr (Or.inl hv))
      exact ⟨v, hv_in, Subtype.ext hvec.symm⟩
    · obtain ⟨v, hv, hvec⟩ := exists_typeIII_of_mem hx3
      have hv_in : v ∈ polytope241IntFinset :=
        (mem_polytope241IntFinset_iff v).mpr (Or.inr (Or.inr hv))
      exact ⟨v, hv_in, Subtype.ext hvec.symm⟩

private lemma polytope241Finset_card : polytope241Finset.card = 2160 := by
  classical
  unfold polytope241Finset
  rw [Finset.card_image_of_injOn, Finset.card_attach, polytope241IntFinset_card]
  intro ⟨v, _⟩ _ ⟨w, _⟩ _ heq
  exact Subtype.ext (vecOfIntScaled_injective (by norm_num : (1 / 4 : ℝ) ≠ 0)
    (congrArg Subtype.val heq))

/-- Finiteness of `polytope241Set`. -/
theorem polytope241Set_finite : polytope241Set.Finite := by
  rw [← coe_polytope241Finset]
  exact Finset.finite_toSet _

/-- Cardinality of `polytope241Set` equals `2160`. -/
theorem polytope241Set_card : polytope241Set_finite.toFinset.card = 2160 := by
  have heq : polytope241Set_finite.toFinset = polytope241Finset := by
    ext x
    rw [Set.Finite.mem_toFinset, ← Finset.mem_coe, coe_polytope241Finset]
  rw [heq, polytope241Finset_card]

/-- Explicit enumeration `omega2160 : Fin 2160 → UnitSphere 7` of the $2_{41}$ polytope
$\overline{\omega}_{2160}$. -/
def omega2160 : Fin 2160 → UnitSphere 7 :=
  fun i ↦ ((polytope241Set_finite.toFinset.equivFinOfCardEq polytope241Set_card).symm i).1

/-- Definitional unfolding of `omega2160`. -/
theorem omega2160_def :
    omega2160 =
      fun i ↦ ((polytope241Set_finite.toFinset.equivFinOfCardEq polytope241Set_card).symm i).1 :=
  by rfl

/-- Injectivity of `omega2160` (`2160` distinct vectors on `S^7`). -/
theorem omega2160_injective : Function.Injective omega2160 := by
  intro i j hij
  rw [omega2160_def] at hij
  exact (polytope241Set_finite.toFinset.equivFinOfCardEq polytope241Set_card).symm.injective
    (Subtype.ext hij)

/-- The range of `omega2160` is `polytope241Set`. -/
@[simp, grind =]
theorem range_omega2160 : Set.range omega2160 = polytope241Set := by
  ext x
  simp only [Set.mem_range, omega2160_def]
  constructor
  · rintro ⟨i, rfl⟩
    exact polytope241Set_finite.mem_toFinset.mp
      ((polytope241Set_finite.toFinset.equivFinOfCardEq polytope241Set_card).symm i).2
  · intro hx
    refine ⟨(polytope241Set_finite.toFinset.equivFinOfCardEq polytope241Set_card)
      ⟨x, polytope241Set_finite.mem_toFinset.mpr hx⟩, ?_⟩
    simp

/-- Negation preserves `polytope241Set`. -/
theorem neg_mem_polytope241Set_iff (x : UnitSphere 7) :
    -x ∈ polytope241Set ↔ x ∈ polytope241Set := by
  have hneg : ∀ y : UnitSphere 7, y ∈ polytope241Set → -y ∈ polytope241Set := by
    intro y hy
    rcases (mem_polytope241Set_iff y).mp hy with hy1 | hy2 | hy3
    · refine (mem_polytope241Set_iff (-y)).mpr (Or.inl ?_)
      rw [mem_polytope241TypeI_iff] at hy1 ⊢
      refine ⟨?_, fun i ↦ ?_⟩
      · convert hy1.1 using 2
        ext i; simp
      · rcases hy1.2 i with h0 | h1 | h2
        · left; rw [coe_neg_sphere, PiLp.neg_apply, h0, neg_zero]
        · right; right; rw [coe_neg_sphere, PiLp.neg_apply, h1]
        · right; left; rw [coe_neg_sphere, PiLp.neg_apply, h2, neg_neg]
    · refine (mem_polytope241Set_iff (-y)).mpr (Or.inr (Or.inl ?_))
      rw [mem_polytope241TypeII_iff] at hy2 ⊢
      refine ⟨?_, fun i ↦ ?_⟩
      · convert hy2.1 using 2
        ext i; simp
      · rcases hy2.2 i with h0 | h1 | h2
        · left; rw [coe_neg_sphere, PiLp.neg_apply, h0, neg_zero]
        · right; right; rw [coe_neg_sphere, PiLp.neg_apply, h1]
        · right; left; rw [coe_neg_sphere, PiLp.neg_apply, h2, neg_neg]
    · refine (mem_polytope241Set_iff (-y)).mpr (Or.inr (Or.inr ?_))
      rw [mem_polytope241TypeIII_iff] at hy3 ⊢
      refine ⟨?_, fun i ↦ ?_, ?_⟩
      · convert hy3.1 using 2
        ext i; simp
      · simpa using hy3.2.1 i
      · have hcompl :
            (Finset.univ.filter fun i : Fin 8 ↦ ((-y : UnitSphere 7) : R8) i < 0) =
              (Finset.univ.filter fun i : Fin 8 ↦ (y : R8) i < 0)ᶜ := by
          ext i
          rw [Finset.mem_filter, Finset.mem_compl, Finset.mem_filter]
          simp only [Finset.mem_univ, true_and, coe_neg_sphere, PiLp.neg_apply, neg_lt_zero]
          have hnz : (y : R8) i ≠ 0 := fun h0 ↦ by
            have := hy3.2.1 i
            rw [h0, abs_zero] at this
            norm_num at this
          constructor
          · intro hgt hlt; linarith
          · intro hnot
            exact lt_of_le_of_ne (not_lt.mp hnot) hnz.symm
        rw [hcompl, Finset.card_compl, Fintype.card_fin]
        rcases hy3.2.2 with ⟨k, hk⟩
        refine ⟨3 - k, ?_⟩
        have hle : (Finset.univ.filter fun i : Fin 8 ↦ (y : R8) i < 0).card ≤ 8 :=
          (Finset.card_filter_le _ _).trans (by simp)
        omega
  exact ⟨fun hx ↦ neg_neg x ▸ hneg (-x) hx, hneg x⟩

/-- Summation over `omega2160` rewritten as a sum over `polytope241IntFinset.attach`. -/
theorem sum_omega2160_eq_sum_intFinset {M : Type*} [AddCommMonoid M]
    (f : UnitSphere 7 → M) :
    ∑ i : Fin 2160, f (omega2160 i) =
      ∑ v ∈ polytope241IntFinset.attach,
        f (poly241ToSphere v.1 (mem_polytope241IntFinset_norm v.2)) := by
  classical
  let e := polytope241Set_finite.toFinset.equivFinOfCardEq polytope241Set_card
  have h1 : ∑ i : Fin 2160, f (omega2160 i) = ∑ x ∈ polytope241Set_finite.toFinset, f x := by
    rw [← Finset.sum_coe_sort polytope241Set_finite.toFinset]
    exact Equiv.sum_comp e.symm (fun x : polytope241Set_finite.toFinset ↦ f x.1)
  have hset : polytope241Set_finite.toFinset = polytope241Finset := by
    ext x
    rw [Set.Finite.mem_toFinset, ← Finset.mem_coe, coe_polytope241Finset]
  rw [h1, hset, polytope241Finset, Finset.sum_image]
  intro ⟨v, _⟩ _ ⟨w, _⟩ _ heq
  exact Subtype.ext (vecOfIntScaled_injective (by norm_num : (1 / 4 : ℝ) ≠ 0)
    (congrArg Subtype.val heq))

/-- Double sum of `f ⟪omega2160 i, omega2160 j⟫` rewritten via `intDot8` over
`polytope241IntFinset`. -/
theorem sum_omega2160_double_eq_intDot8 (f : ℝ → ℝ) :
    ∑ i : Fin 2160, ∑ j : Fin 2160,
        f ⟪(omega2160 i : EuclideanSpace ℝ (Fin 8)),
          (omega2160 j : EuclideanSpace ℝ (Fin 8))⟫ =
      ∑ v ∈ polytope241IntFinset, ∑ w ∈ polytope241IntFinset,
        f ((intDot8 v w : ℝ) / 16) := by
  have hinner : ∀ x : UnitSphere 7,
      ∑ j : Fin 2160, f ⟪(x : R8), (omega2160 j : R8)⟫ =
        ∑ w ∈ polytope241IntFinset, f ⟪(x : R8), vecOfIntScaled (1 / 4) w⟫ := by
    intro x
    rw [sum_omega2160_eq_sum_intFinset (fun y ↦ f ⟪(x : R8), (y : R8)⟫)]
    simp_rw [poly241ToSphere_coe]
    exact Finset.sum_attach polytope241IntFinset
      (fun w ↦ f ⟪(x : R8), vecOfIntScaled (1 / 4) w⟫)
  simp_rw [hinner]
  rw [sum_omega2160_eq_sum_intFinset
    (fun y ↦ ∑ w ∈ polytope241IntFinset, f ⟪(y : R8), vecOfIntScaled (1 / 4) w⟫)]
  have hattach := Finset.sum_attach polytope241IntFinset
    (fun v ↦ ∑ w ∈ polytope241IntFinset, f ⟪vecOfIntScaled (1 / 4) v, vecOfIntScaled (1 / 4) w⟫)
  have hcongr : (∑ v ∈ polytope241IntFinset.attach,
      ∑ w ∈ polytope241IntFinset,
        f ⟪(poly241ToSphere v.1 (mem_polytope241IntFinset_norm v.2) : R8),
          vecOfIntScaled (1 / 4) w⟫) =
      ∑ v ∈ polytope241IntFinset.attach,
        ∑ w ∈ polytope241IntFinset, f ⟪vecOfIntScaled (1 / 4) v.1, vecOfIntScaled (1 / 4) w⟫ :=
    Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ by
      rw [poly241ToSphere_coe]
  rw [hcongr, hattach]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  rw [inner_vecOfIntScaled]
  congr 1
  ring

/-- The coordinate sum of every integer representative `v ∈ polytope241IntFinset` is divisible by
`4`. -/
theorem four_dvd_sum_of_mem_polytope241IntFinset {v : Fin 8 → ℤ}
    (hv : v ∈ polytope241IntFinset) : 4 ∣ ∑ j : Fin 8, v j := by
  rcases (mem_polytope241IntFinset_iff v).mp hv with h1 | h2 | h3
  · rcases (mem_typeIIntFinset_iff v).mp h1 with ⟨S, hS, T, hTS, rfl⟩
    rw [Finset.sum_congr rfl fun j _ ↦ show vec241I S T j =
        (if j ∈ S then (2 : ℤ) else 0) - (if j ∈ T then (4 : ℤ) else 0) by
        simp only [vec241I_apply]
        by_cases hjT : j ∈ T
        · simp [hTS hjT, hjT]
        · by_cases hjS : j ∈ S <;> simp [hjS, hjT],
      Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_ite_mem,
      Finset.univ_inter, Finset.sum_const, Finset.sum_const, hS]
    exact ⟨2 - (T.card : ℤ), by simp; ring⟩
  · rcases (mem_typeIIIntFinset_iff v).mp h2 with ⟨k, neg, rfl⟩
    rw [show ∑ j : Fin 8, vec241II k neg j = if neg then -4 else 4 by simp [vec241II_apply]]
    cases neg <;> decide
  · rcases (mem_typeIIIIntFinset_iff v).mp h3 with ⟨k, T', hk_not, rfl⟩
    set Nv : Finset (Fin 8) := if Even T'.card then insert k T' else T'
    have hNv_odd : Odd Nv.card := by
      dsimp only [Nv]; split_ifs with he
      · rw [Finset.card_insert_of_notMem hk_not]; rcases he with ⟨m, hm⟩; exact ⟨m, by omega⟩
      · exact Nat.not_even_iff_odd.mp he
    rw [Finset.sum_congr rfl fun j _ ↦ show vec241III k T' j =
        (1 - if j ∈ Nv then (2 : ℤ) else 0) +
          (if j = k then (if k ∈ Nv then (-2 : ℤ) else 2) else 0) by
        rw [vec241III_apply]; change (if j = k then 3 else 1) * (if j ∈ Nv then -1 else 1) = _
        by_cases hjk : j = k
        · subst hjk; by_cases hm : j ∈ Nv <;> simp [hm]
        · by_cases hm : j ∈ Nv <;> simp [hjk, hm],
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, nsmul_eq_mul, Nat.cast_ofNat, mul_one]
    rcases hNv_odd with ⟨m, hm⟩
    by_cases hkN : k ∈ Nv <;> simp only [hkN, ↓reduceIte]
    · exact ⟨1 - (m : ℤ), by omega⟩
    · exact ⟨2 - (m : ℤ), by omega⟩

/-- Lattice characterization of `polytope241IntFinset`: an integer vector `v : Fin 8 → ℤ` belongs
to `polytope241IntFinset` if and only if its squared norm is `16`, its coordinate sum is divisible
by `4`, and its coordinates all have the same parity. -/
theorem mem_polytope241IntFinset_iff_char (v : Fin 8 → ℤ) :
    v ∈ polytope241IntFinset ↔
      intDot8 v v = 16 ∧ (4 ∣ ∑ i : Fin 8, v i) ∧
        ((∀ i, Even (v i)) ∨ (∀ i, Odd (v i))) := by
  constructor
  · intro hv
    refine ⟨mem_polytope241IntFinset_norm hv, four_dvd_sum_of_mem_polytope241IntFinset hv, ?_⟩
    rcases (mem_polytope241IntFinset_iff v).mp hv with h1 | h2 | h3
    · left; intro i; rcases (mem_typeIIntFinset_iff v).mp h1 with ⟨_, _, _, _, rfl⟩
      simp only [vec241I_apply]; split_ifs <;> decide
    · left; intro i; rcases (mem_typeIIIntFinset_iff v).mp h2 with ⟨_, _, rfl⟩
      simp only [vec241II_apply]; split_ifs <;> decide
    · right; intro i; rcases (mem_typeIIIIntFinset_iff v).mp h3 with ⟨_, _, _, rfl⟩
      simp only [vec241III_apply]; split_ifs <;> decide
  · rintro ⟨hnorm, hdvd, heven | hodd⟩
    · rw [intDot8_def] at hnorm
      have hsq_le : ∀ i : Fin 8, v i * v i ≤ 16 := fun i ↦
        (Finset.single_le_sum (f := fun j : Fin 8 ↦ v j * v j)
          (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i)).trans_eq hnorm
      have hval : ∀ i : Fin 8, v i = 0 ∨ v i = 2 ∨ v i = -2 ∨ v i = 4 ∨ v i = -4 := fun i ↦ by
        rcases heven i with ⟨a, ha⟩; have hle := hsq_le i; rw [ha] at hle
        have : -2 ≤ a ∧ a ≤ 2 := ⟨by nlinarith, by nlinarith⟩; omega
      by_cases hex4 : ∃ k : Fin 8, v k = 4 ∨ v k = -4
      · rcases hex4 with ⟨k, hk4⟩
        have hk_sq : v k * v k = 16 := by rcases hk4 with h | h <;> rw [h] <;> norm_num
        have hother : ∀ i ≠ k, v i = 0 := fun i hik ↦ by
          have := Finset.add_sum_erase Finset.univ (fun j ↦ v j * v j) (Finset.mem_univ k)
          have := Finset.single_le_sum (f := fun j : Fin 8 ↦ v j * v j)
            (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩)
          nlinarith [mul_self_nonneg (v i)]
        refine (mem_polytope241IntFinset_iff v).mpr (Or.inr (Or.inl ((mem_typeIIIntFinset_iff v).mpr
          (hk4.elim (fun h ↦ ⟨k, false, ?_⟩) (fun h ↦ ⟨k, true, ?_⟩))))) <;>
          (ext i; simp only [vec241II_apply]; by_cases hik : i = k <;> simp [hik, h, hother])
      · push Not at hex4
        have hval2 : ∀ i : Fin 8, v i = 0 ∨ v i = 2 ∨ v i = -2 := fun i ↦ by
          rcases hval i with h | h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
          · exact absurd h (hex4 i).1
          · exact absurd h (hex4 i).2
        rw [Finset.sum_congr rfl fun i _ ↦ show v i * v i = if v i ≠ 0 then (4 : ℤ) else 0 by
            rcases hval2 i with h | h | h <;> simp [h],
          Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul] at hnorm
        let S := Finset.univ.filter fun i : Fin 8 ↦ v i ≠ 0
        have hSc : S.card = 4 := by change (S.card : ℤ) * 4 = 16 at hnorm; omega
        let T := S.filter fun i : Fin 8 ↦ v i = -2
        refine (mem_polytope241IntFinset_iff v).mpr (Or.inl ((mem_typeIIntFinset_iff v).mpr
          ⟨S, hSc, T, Finset.filter_subset _ S, ?_⟩))
        ext i; simp only [vec241I_apply]
        rcases hval2 i with h | h | h <;> simp [S, T, h]
    · rw [intDot8_def] at hnorm
      have hge1 : ∀ i : Fin 8, 1 ≤ v i * v i := fun i ↦ by
        rcases hodd i with ⟨a, ha⟩; rw [ha]; rcases le_or_gt 0 a with h | h <;> nlinarith
      have hle9 : ∀ i : Fin 8, v i * v i ≤ 9 := fun i ↦ by
        have := Finset.add_sum_erase Finset.univ (fun j ↦ v j * v j) (Finset.mem_univ i)
        have hrest := Finset.card_nsmul_le_sum (Finset.univ.erase i) (fun j ↦ v j * v j) 1
          (fun j _ ↦ hge1 j)
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one] at hrest; omega
      have hval4 : ∀ i : Fin 8, v i = 1 ∨ v i = -1 ∨ v i = 3 ∨ v i = -3 := fun i ↦ by
        rcases hodd i with ⟨a, ha⟩; have h9 := hle9 i; rw [ha] at h9
        have : -2 ≤ a ∧ a ≤ 1 := ⟨by nlinarith, by nlinarith⟩; omega
      rw [Finset.sum_congr rfl fun i _ ↦ show v i * v i = 1 + if |v i| = 3 then (8 : ℤ) else 0 by
          rcases hval4 i with h | h | h | h <;> rw [h] <;> decide,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        nsmul_eq_mul] at hnorm
      obtain ⟨k, hk⟩ := Finset.card_eq_one.mp (by omega :
        (Finset.univ.filter fun i : Fin 8 ↦ |v i| = 3).card = 1)
      have h3iff : ∀ i : Fin 8, |v i| = 3 ↔ i = k := fun i ↦ by simpa using Finset.ext_iff.mp hk i
      let Nv := Finset.univ.filter fun i : Fin 8 ↦ v i < 0
      have hv_eq : ∀ i : Fin 8, v i = (if i = k then (3 : ℤ) else 1) * (if i ∈ Nv then -1 else 1) :=
        fun i ↦ by
          have hlt : i ∈ Nv ↔ v i < 0 := by simp [Nv]
          rcases hval4 i with h | h | h | h
          · have hik : i ≠ k := fun he ↦ by
              have := (h3iff i).mpr he; rw [h] at this; norm_num at this
            simp [h, hik, show i ∉ Nv by rw [hlt, h]; decide]
          · have hik : i ≠ k := fun he ↦ by
              have := (h3iff i).mpr he; rw [h] at this; norm_num at this
            simp [h, hik, show i ∈ Nv by rw [hlt, h]; decide]
          · have hik : i = k := (h3iff i).mp (by rw [h]; decide); subst hik
            simp [h, show i ∉ Nv by rw [hlt, h]; decide]
          · have hik : i = k := (h3iff i).mp (by rw [h]; decide); subst hik
            simp [h, show i ∈ Nv by rw [hlt, h]; decide]
      have hsum : ∑ i : Fin 8, v i =
          8 - 2 * (Nv.card : ℤ) + (if k ∈ Nv then (-2 : ℤ) else 2) := by
        rw [Finset.sum_congr rfl fun i _ ↦ show v i = (1 - if i ∈ Nv then (2 : ℤ) else 0) +
            (if i = k then (if k ∈ Nv then (-2 : ℤ) else 2) else 0) by
            rw [hv_eq i]; by_cases hik : i = k
            · subst hik; by_cases hm : i ∈ Nv <;> simp [hm]
            · by_cases hm : i ∈ Nv <;> simp [hik, hm],
          Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte, nsmul_eq_mul, Nat.cast_ofNat, mul_one]; ring
      rw [hsum] at hdvd
      have hoddN : Odd Nv.card := by
        rcases hdvd with ⟨q, hq⟩
        by_cases hm : k ∈ Nv <;> simp only [hm, ↓reduceIte] at hq
        · exact ⟨(3 - 2 * q).toNat / 2, by omega⟩
        · exact ⟨(5 - 2 * q).toNat / 2, by omega⟩
      let T' := Nv.erase k
      have hTeq : (if Even T'.card then insert k T' else T') = Nv := by
        by_cases hmem : k ∈ Nv
        · have hc : T'.card + 1 = Nv.card := Finset.card_erase_add_one hmem
          have he : Even T'.card := by rcases hoddN with ⟨m, hm⟩; exact ⟨m, by omega⟩
          rw [ite_eq_left_iff.mpr fun h ↦ absurd he h, Finset.insert_erase hmem]
        · have hTe : T' = Nv := Finset.erase_eq_of_notMem hmem
          rw [ite_eq_right_iff.mpr fun h ↦ absurd (hTe ▸ h) (Nat.not_even_iff_odd.mpr hoddN), hTe]
      refine (mem_polytope241IntFinset_iff v).mpr (Or.inr (Or.inr
        ((mem_typeIIIIntFinset_iff v).mpr ⟨k, T', Finset.notMem_erase k Nv, ?_⟩)))
      ext i; simp only [vec241III_apply, hTeq]; exact (hv_eq i).symm

end Papers.arxiv_2301_06623

end

