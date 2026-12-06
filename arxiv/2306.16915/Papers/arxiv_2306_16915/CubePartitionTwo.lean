module

/- Source paper attribution (adapted work):
   Adapted from: Swastik Kopparty and Vishvajeet N, "Extracting Mergers and Projections of
   Partitions", arXiv:2306.16915v1, https://arxiv.org/abs/2306.16915v1. Copyright (c) 2023
   Swastik Kopparty and Vishvajeet N, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the preprint;
   no endorsement by the original authors is implied.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2306_16915.Defs

/-!
# Seedless Multimergers and 2-Part Cube Projections

Formalization of Section 5 of Kopparty and Vishvajeet N, "Extracting Mergers and Projections of
Partitions": the equivalence between seedless 1-bit output multimergers and 2-part partitions of
`[N]^t` with small `s`-dimensional axis-parallel projections, the majority partitioning scheme
`maj3` on `[0, 1]^3`, the sharp `3 / 4` lower bound for 2-part partitions of `[N]^3`, and its
open-cover corollary on `[0, 1]^3`.

## Main declarations

- **Seedless 1-bit multimergers**: `discreteMaj3`,
  `isStrongExtractingMultimerger_seed_zero_iff_weak`, `seedless_multimerger_oneBit_iff_partition`,
  `seedless_strong_multimerger_oneBit_iff_partition`.
- **Majority scheme on the 3-cube**: `unitCube3`, `maj3`, `projXY`, `projYZ`, `projXZ`, `dProjXY`,
  `dProjYZ`, `dProjXZ`, `maj3_proj_volume_eq`, `maj3_proj_volume_le`.
- **2-part cube projection lower bound**: `two_part_cube_proj_ge`, `open_cover_two_part_cube_proj`.
- **Theorem 5 counterexample**: `exists_strongExtractingMultimerger_oneThird_two`,
  `not_exists_partition_unrepaired_oneThird`, `not_paper_seedless_multimerger_iff_unrepaired`.

## Source correspondence

`projpart.tex` (Section 5, Section 5.2, Theorem 5, Section 5.3, Definition 8, Lemma 3, Theorem 6,
and Corollary 1).
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2306_16915

/-! ### Seedless 1-bit multimergers and 2-part projections -/

section SeedlessMultimergers

private lemma univ_fin_one_bool_pair :
    (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) ∧
      (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ ↦ false, fun _ ↦ true} := by
  refine ⟨fun h ↦ Bool.false_ne_true (congrFun h 0), ?_⟩
  ext f; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  cases hf : f 0
  · left; ext i; rw [Fin.eq_zero i, hf]
  · right; ext i; rw [Fin.eq_zero i, hf]

private lemma statisticalDistance_fin_one_bool_eq (P : PMF (Fin 1 → Bool)) :
    Computability.statisticalDistance P (PMF.uniformFintype (Fin 1 → Bool)) =
      |(P fun _ ↦ false).toReal - 1 / 2| := by
  let b₀ : Fin 1 → Bool := fun _ ↦ false
  let b₁ : Fin 1 → Bool := fun _ ↦ true
  obtain ⟨hne, huniv⟩ := univ_fin_one_bool_pair
  have hsum : (P b₀).toReal + (P b₁).toReal = 1 := by
    have h1 := P.isProbDist_toProbDist.sum_eq_one
    simp_rw [PMF.toProbDist_apply] at h1
    rwa [huniv, Finset.sum_pair hne] at h1
  have hunif : ∀ b : Fin 1 → Bool, (PMF.uniformFintype (Fin 1 → Bool) b).toReal = 1 / 2 :=
    fun b ↦ by rw [PMF.uniformFintype_apply]; simp
  rw [Computability.statisticalDistance_def, huniv, Finset.sum_pair hne, hunif b₀, hunif b₁,
    show (P b₁).toReal - (1 / 2 : ℝ) = -((P b₀).toReal - (1 / 2 : ℝ)) by linarith, abs_neg]
  ring

private lemma statisticalDistance_fin_one_bool_le_iff (P : PMF (Fin 1 → Bool)) (ε : ℝ) :
    Computability.statisticalDistance P (PMF.uniformFintype (Fin 1 → Bool)) ≤ ε ↔
      (P fun _ ↦ false).toReal ≤ 1 / 2 + ε ∧ (P fun _ ↦ true).toReal ≤ 1 / 2 + ε := by
  let b₀ : Fin 1 → Bool := fun _ ↦ false
  let b₁ : Fin 1 → Bool := fun _ ↦ true
  obtain ⟨hne, huniv⟩ := univ_fin_one_bool_pair
  have hsum : (P b₀).toReal + (P b₁).toReal = 1 := by
    have h1 := P.isProbDist_toProbDist.sum_eq_one
    simp_rw [PMF.toProbDist_apply] at h1
    rwa [huniv, Finset.sum_pair hne] at h1
  rw [statisticalDistance_fin_one_bool_eq, abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

private lemma uniform_fin_zero_bind_eq {α γ : Type*} (X : PMF α)
    (E : α → (Fin 0 → Bool) → γ) :
    (X.bind fun x ↦ (PMF.uniformFintype (Fin 0 → Bool)).map fun j ↦ E x j) =
      X.map fun x ↦ E x Fin.elim0 := by
  have hunif0 : PMF.uniformFintype (Fin 0 → Bool) = PMF.pure Fin.elim0 := by
    ext j
    rw [Subsingleton.elim j Fin.elim0, PMF.uniformFintype_apply, Fintype.card_fun,
      Fintype.card_fin, pow_zero, Nat.cast_one, inv_one]
    simp [PMF.pure_apply]
  rw [hunif0]
  simp only [PMF.pure_map]
  change X.bind (PMF.pure ∘ fun x ↦ E x Fin.elim0) = _
  rw [PMF.bind_pure_comp]

private lemma toReal_map_apply_eq_sum {α β : Type*} [Fintype α] [DecidableEq β]
    (X : PMF α) (f : α → β) (y : β) :
    ((X.map f) y).toReal = ∑ x : α, if y = f x then (X x).toReal else 0 := by
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun x _ ↦ by split_ifs <;> simp [PMF.apply_ne_top]]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs <;> simp

/-- For seed length `d = 0` and `1`-bit output, strong and weak `(ε, s)`-extracting multimergers
coincide for every `ε : ℝ`. -/
theorem isStrongExtractingMultimerger_seed_zero_iff_weak {n t s : ℕ} {ε : ℝ}
    {E : (Fin t → Fin n → Bool) → (Fin 0 → Bool) → (Fin 1 → Bool)} :
    IsStrongExtractingMultimerger ε s E ↔ IsWeakExtractingMultimerger ε s E := by
  rw [isStrongExtractingMultimerger_iff, isWeakExtractingMultimerger_iff]
  refine forall₂_congr fun X _ ↦ ?_
  rw [uniform_fin_zero_bind_eq, pow_zero, mul_one]
  refine ⟨fun ⟨S, hSc, hSd⟩ ↦ ?_, fun hdist ↦ ?_⟩
  · rcases lt_or_ge ε 1 with _ | hε1
    · obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.cast_pos.mp (by linarith : (0 : ℝ) < S.card))
      simpa [Subsingleton.elim j Fin.elim0] using hSd j hj
    · exact (Computability.statisticalDistance_le_one _ _).trans hε1
  · rcases lt_or_ge ε 1 with _ | hε1
    · refine ⟨{Fin.elim0}, ?_, fun j hj ↦ ?_⟩
      · simp [(Computability.statisticalDistance_nonneg _ _).trans hdist]
      · simpa [Finset.mem_singleton.mp hj] using hdist
    · exact ⟨∅, by simp [hε1], fun _ h ↦ absurd h (Finset.notMem_empty _)⟩

private lemma proj_ncard_le_of_weak_multimerger {n t s : ℕ} (hs : 1 ≤ s) {ε : ℝ}
    {E : (Fin t → Fin n → Bool) → (Fin 0 → Bool) → (Fin 1 → Bool)}
    (hE : IsWeakExtractingMultimerger ε s E) (b : Bool) (U : Finset (Fin t))
    (hU : U.card = s) :
    ((U.restrict '' {x | E x Fin.elim0 0 = b}).ncard : ℝ) ≤
      (1 / 2 + ε) * ((2 ^ n : ℕ) : ℝ) ^ s := by
  classical
  let S : Set (Fin t → Fin n → Bool) := {x | E x Fin.elim0 0 = b}
  let g : (↥U → Fin n → Bool) → (Fin t → Fin n → Bool) := fun u ↦
    if h : u ∈ U.restrict '' S then Classical.choose h
    else fun i ↦ if hi : i ∈ U then u ⟨i, hi⟩ else fun _ ↦ false
  have hg_res : ∀ u, U.restrict (g u) = u := fun u ↦ by
    dsimp only [g]
    split_ifs with h
    · exact (Classical.choose_spec h).2
    · ext ⟨i, hi⟩ k; simp [hi]
  have hg_mem : ∀ u ∈ U.restrict '' S, g u ∈ S := fun u h ↦ by
    dsimp only [g]
    split_ifs
    exact (Classical.choose_spec h).1
  let eU : Fin s ≃ ↥U := (Fintype.equivFinOfCardEq (by simpa using hU)).symm
  let ι : Fin s ↪ Fin t := ⟨fun j ↦ (eU j).1, fun a c h ↦ eU.injective (Subtype.ext h)⟩
  let eFun : (↥U → Fin n → Bool) ≃ (Fin s → Fin n → Bool) :=
    { toFun := fun u j ↦ u (eU j)
      invFun := fun v u ↦ v (eU.symm u)
      left_inv := fun u ↦ funext fun _ ↦ by simp
      right_inv := fun v ↦ funext fun _ ↦ by simp }
  let X : PMF (Fin t → Fin n → Bool) := (PMF.uniformFintype (↥U → Fin n → Bool)).map g
  have hX : IsSWhereRandomSource t s X := by
    rw [isSWhereRandomSource_iff]
    refine ⟨hs, ι, ?_⟩
    rw [PMF.map_comp, show (fun x : Fin t → Fin n → Bool ↦ fun j : Fin s ↦ x (ι j)) ∘ g =
      eFun from funext fun u ↦ funext fun j ↦ by
        change g u (eU j).1 = u (eU j)
        exact congrFun (hg_res u) (eU j), map_uniformFintype_equiv eFun]
  have hdist := (isWeakExtractingMultimerger_iff.mp hE) X hX
  rw [uniform_fin_zero_bind_eq, statisticalDistance_fin_one_bool_le_iff] at hdist
  let bVec : Fin 1 → Bool := fun _ ↦ b
  have hprob_le : ((X.map fun x ↦ E x Fin.elim0) bVec).toReal ≤ 1 / 2 + ε := by
    cases b
    · simpa [bVec] using hdist.1
    · simpa [bVec] using hdist.2
  have hcardU : Fintype.card (↥U → Fin n → Bool) = (2 ^ n) ^ s := by
    simp [hU]
  have hprob_ge : ((U.restrict '' S).ncard : ℝ) / ((2 ^ n : ℕ) : ℝ) ^ s ≤
      ((X.map fun x ↦ E x Fin.elim0) bVec).toReal := by
    rw [PMF.map_comp, toReal_map_apply_eq_sum]
    have hsum_ge : ∑ u ∈ (U.restrict '' S).toFinset, (((2 ^ n : ℕ) : ℝ) ^ s)⁻¹ ≤
        ∑ u : ↥U → Fin n → Bool,
          if bVec = E (g u) Fin.elim0 then
            (PMF.uniformFintype (↥U → Fin n → Bool) u).toReal
          else 0 := by
      calc ∑ u ∈ (U.restrict '' S).toFinset, (((2 ^ n : ℕ) : ℝ) ^ s)⁻¹
          = ∑ u ∈ (U.restrict '' S).toFinset,
              if bVec = E (g u) Fin.elim0 then
                (PMF.uniformFintype (↥U → Fin n → Bool) u).toReal
              else 0 := by
            refine Finset.sum_congr rfl fun u hu ↦ ?_
            have huS : u ∈ U.restrict '' S := (Set.mem_toFinset).mp hu
            have hEq : bVec = E (g u) Fin.elim0 := by
              ext i; rw [Fin.eq_zero i]; exact (hg_mem u huS).symm
            simp [hEq, PMF.uniformFintype_apply, hcardU]
        _ ≤ ∑ u : ↥U → Fin n → Bool,
              if bVec = E (g u) Fin.elim0 then
                (PMF.uniformFintype (↥U → Fin n → Bool) u).toReal
              else 0 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun u _ _ ↦ by split_ifs <;> positivity
    rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card'] at hsum_ge
    simpa [div_eq_mul_inv] using hsum_ge
  have hpos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) ^ s := by positivity
  exact (div_le_iff₀ hpos).mp (hprob_ge.trans hprob_le)

private lemma isWeakExtractingMultimerger_of_partition {n t s : ℕ} {ε : ℝ}
    {A B : Set (Fin t → Fin n → Bool)}
    (hproj : ∀ U : Finset (Fin t), U.card = s →
      ((U.restrict '' A).ncard : ℝ) ≤ (1 / 2 + ε) * ((2 ^ n : ℕ) : ℝ) ^ s ∧
      ((U.restrict '' B).ncard : ℝ) ≤ (1 / 2 + ε) * ((2 ^ n : ℕ) : ℝ) ^ s)
    {E : (Fin t → Fin n → Bool) → (Fin 0 → Bool) → (Fin 1 → Bool)}
    (hEA : ∀ x, E x Fin.elim0 0 = false ↔ x ∈ A)
    (hEB : ∀ x, E x Fin.elim0 0 = true ↔ x ∈ B) :
    IsWeakExtractingMultimerger ε s E := by
  classical
  rw [isWeakExtractingMultimerger_iff]
  rintro X ⟨_, ι, hι⟩
  rw [uniform_fin_zero_bind_eq, statisticalDistance_fin_one_bool_le_iff]
  let U : Finset (Fin t) := Finset.univ.image ι
  have hUcard : U.card = s := by
    rw [Finset.card_image_of_injective _ ι.injective, Finset.card_univ, Fintype.card_fin]
  let φ : Fin s ≃ ↥U := Equiv.ofBijective
    (fun j ↦ ⟨ι j, Finset.mem_image_of_mem ι (Finset.mem_univ j)⟩)
    ⟨fun a c h ↦ ι.injective (congrArg Subtype.val h),
     fun ⟨i, hi⟩ ↦ by obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi; exact ⟨j, Subtype.ext hj⟩⟩
  let eProj : (Fin s → Fin n → Bool) ≃ (↥U → Fin n → Bool) :=
    { toFun := fun y u ↦ y (φ.symm u)
      invFun := fun v j ↦ v (φ j)
      left_inv := fun y ↦ funext fun _ ↦ by simp
      right_inv := fun v ↦ funext fun _ ↦ by simp }
  have hXmap : X.map U.restrict = PMF.uniformFintype (↥U → Fin n → Bool) := by
    have hcomp : U.restrict = eProj ∘ fun x : Fin t → Fin n → Bool ↦ fun j : Fin s ↦ x (ι j) :=
      funext fun x ↦ funext fun u ↦ (congrArg x (congrArg Subtype.val (φ.apply_symm_apply u))).symm
    rw [hcomp, ← PMF.map_comp, hι, map_uniformFintype_equiv eProj]
  have hcardU : Fintype.card (↥U → Fin n → Bool) = (2 ^ n) ^ s := by
    simp [hUcard]
  have hpos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) ^ s := by positivity
  have hbound : ∀ (b : Bool) (S : Set (Fin t → Fin n → Bool)),
      (∀ x, E x Fin.elim0 0 = b ↔ x ∈ S) →
      ((U.restrict '' S).ncard : ℝ) ≤ (1 / 2 + ε) * ((2 ^ n : ℕ) : ℝ) ^ s →
      ((X.map fun x ↦ E x Fin.elim0) fun _ ↦ b).toReal ≤ 1 / 2 + ε := by
    intro b S hES hS
    rw [toReal_map_apply_eq_sum]
    have hle1 : ∑ x : Fin t → Fin n → Bool,
        (if (fun _ : Fin 1 ↦ b) = E x Fin.elim0 then (X x).toReal else 0) ≤
        ∑ x : Fin t → Fin n → Bool,
          if U.restrict x ∈ (U.restrict '' S).toFinset then (X x).toReal else 0 := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso
        have hxS : x ∈ S := (hES x).mp (congrFun h1.symm 0)
        exact h2 ((Set.mem_toFinset).mpr ⟨x, hxS, rfl⟩)
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
    have hsum_eq : (∑ x : Fin t → Fin n → Bool,
        if U.restrict x ∈ (U.restrict '' S).toFinset then (X x).toReal else 0) =
        ∑ u ∈ (U.restrict '' S).toFinset, ((X.map U.restrict) u).toReal := by
      simp_rw [toReal_map_apply_eq_sum X U.restrict]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : U.restrict x ∈ (U.restrict '' S).toFinset
      · simp only [hx, ↓reduceIte]
        rw [Finset.sum_eq_single (U.restrict x)]
        · simp
        · intro u _ hne; simp [hne]
        · intro hnot; exact absurd hx hnot
      · simp only [hx, ↓reduceIte]
        exact (Finset.sum_eq_zero fun u hu ↦ by
          have hne : u ≠ U.restrict x := fun heq ↦ hx (heq ▸ hu)
          simp [hne]).symm
    have hunif_sum : ∑ u ∈ (U.restrict '' S).toFinset, ((X.map U.restrict) u).toReal =
        ((U.restrict '' S).ncard : ℝ) / ((2 ^ n : ℕ) : ℝ) ^ s := by
      simp_rw [hXmap, PMF.uniformFintype_apply, hcardU]
      rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card']
      simp [div_eq_mul_inv]
    exact hle1.trans ((hsum_eq.trans hunif_sum).trans_le ((div_le_iff₀ hpos).mpr hS))
  exact ⟨hbound false A hEA (hproj U hUcard).1, hbound true B hEB (hproj U hUcard).2⟩

/-- Section 5.2 theorem: a seedless 1-bit output weak `(ε, s)`-extracting multimerger exists if
and only if `{0, 1}^{n × t}` admits a 2-partition `(A, B)` whose `s`-coordinate projections all
have size at most `(1 / 2 + ε) * (2 ^ n) ^ s`. -/
theorem seedless_multimerger_oneBit_iff_partition {n t s : ℕ} (hs : 1 ≤ s) {ε : ℝ} :
    (∃ E : (Fin t → Fin n → Bool) → (Fin 0 → Bool) → (Fin 1 → Bool),
      IsWeakExtractingMultimerger ε s E) ↔
    ∃ A B : Set (Fin t → Fin n → Bool),
      A ∪ B = Set.univ ∧ Disjoint A B ∧
      ∀ U : Finset (Fin t), U.card = s →
        ((U.restrict '' A).ncard : ℝ) ≤ (1 / 2 + ε) * ((2 ^ n : ℕ) : ℝ) ^ s ∧
        ((U.restrict '' B).ncard : ℝ) ≤ (1 / 2 + ε) * ((2 ^ n : ℕ) : ℝ) ^ s := by
  classical
  constructor
  · rintro ⟨E, hE⟩
    refine ⟨{x | E x Fin.elim0 0 = false}, {x | E x Fin.elim0 0 = true}, ?_, ?_, fun U hU ↦ ?_⟩
    · ext x; cases E x Fin.elim0 0 <;> simp
    · exact Set.disjoint_left.mpr fun x h1 h2 ↦ Bool.false_ne_true (h1.symm.trans h2)
    · exact ⟨proj_ncard_le_of_weak_multimerger hs hE false U hU,
        proj_ncard_le_of_weak_multimerger hs hE true U hU⟩
  · rintro ⟨A, B, hcov, hdisj, hproj⟩
    refine ⟨fun x _ _ ↦ decide (x ∈ B),
      isWeakExtractingMultimerger_of_partition hproj (fun x ↦ ?_) (fun x ↦ ?_)⟩
    · simp only [decide_eq_false_iff_not]
      exact ⟨fun hx ↦ (Set.mem_union _ _ _ |>.mp (hcov ▸ Set.mem_univ x)).resolve_right hx,
        fun hxA hxB ↦ Set.disjoint_left.mp hdisj hxA hxB⟩
    · simp

/-- Strong-multimerger counterpart of `seedless_multimerger_oneBit_iff_partition` for zero seed
length `d = 0`. -/
theorem seedless_strong_multimerger_oneBit_iff_partition {n t s : ℕ} (hs : 1 ≤ s) {ε : ℝ} :
    (∃ E : (Fin t → Fin n → Bool) → (Fin 0 → Bool) → (Fin 1 → Bool),
      IsStrongExtractingMultimerger ε s E) ↔
    ∃ A B : Set (Fin t → Fin n → Bool),
      A ∪ B = Set.univ ∧ Disjoint A B ∧
      ∀ U : Finset (Fin t), U.card = s →
        ((U.restrict '' A).ncard : ℝ) ≤ (1 / 2 + ε) * ((2 ^ n : ℕ) : ℝ) ^ s ∧
        ((U.restrict '' B).ncard : ℝ) ≤ (1 / 2 + ε) * ((2 ^ n : ℕ) : ℝ) ^ s :=
  (exists_congr fun _ ↦ isStrongExtractingMultimerger_seed_zero_iff_weak).trans
    (seedless_multimerger_oneBit_iff_partition hs)

/-- Discrete `3`-bit majority multimerger on `(Fin 3 → Fin 1 → Bool)` with empty seed. -/
@[expose, nolint defsWithUnderscore]
def discreteMaj3 (x : Fin 3 → Fin 1 → Bool) (_ : Fin 0 → Bool) : Fin 1 → Bool :=
  fun _ ↦ (x 0 0 && x 1 0) || (x 1 0 && x 2 0) || (x 0 0 && x 2 0)

/-- Definitional unfolding of `discreteMaj3`. -/
theorem discreteMaj3_def : discreteMaj3 = fun x _ _ ↦
    (x 0 0 && x 1 0) || (x 1 0 && x 2 0) || (x 0 0 && x 2 0) := rfl

/-- Pointwise evaluation of `discreteMaj3`. -/
@[simp, grind =] theorem discreteMaj3_apply (x : Fin 3 → Fin 1 → Bool) (j : Fin 0 → Bool)
    (k : Fin 1) :
    discreteMaj3 x j k = ((x 0 0 && x 1 0) || (x 1 0 && x 2 0) || (x 0 0 && x 2 0)) := rfl

/-- `discreteMaj3` witnesses existence of a strong `(1 / 3, 2)`-extracting multimerger at
`n = 1, t = 3, s = 2, ε = 1 / 3`. -/
theorem exists_strongExtractingMultimerger_oneThird_two :
    ∃ E : (Fin 3 → Fin 1 → Bool) → (Fin 0 → Bool) → (Fin 1 → Bool),
      IsStrongExtractingMultimerger (1 / 3 : ℝ) 2 E := by
  classical
  refine ⟨discreteMaj3, isStrongExtractingMultimerger_seed_zero_iff_weak.mpr ?_⟩
  let A : Set (Fin 3 → Fin 1 → Bool) := {x | discreteMaj3 x Fin.elim0 0 = false}
  let B : Set (Fin 3 → Fin 1 → Bool) := {x | discreteMaj3 x Fin.elim0 0 = true}
  have hA_iff : ∀ x, discreteMaj3 x Fin.elim0 0 = false ↔ x ∈ A := fun _ ↦ Iff.rfl
  have hB_iff : ∀ x, discreteMaj3 x Fin.elim0 0 = true ↔ x ∈ B := fun _ ↦ Iff.rfl
  refine isWeakExtractingMultimerger_of_partition (fun U hU ↦ ?_) hA_iff hB_iff
  have hsubU : ∀ b : Bool, ∃ u₀ : ↥U → Fin 1 → Bool, u₀ ∉ U.restrict ''
      {x : Fin 3 → Fin 1 → Bool | discreteMaj3 x Fin.elim0 0 = b} := fun b ↦ by
    refine ⟨fun _ _ ↦ !b, ?_⟩
    rintro ⟨x, hx, hux⟩
    have hval : ∀ i ∈ U, x i 0 = !b := fun i hi ↦ by
      have := congrFun (congrFun hux ⟨i, hi⟩) 0
      simpa using this
    obtain ⟨a, ha, c, hc, hac⟩ := Finset.one_lt_card.mp (by omega : 1 < U.card)
    have hxa := hval a ha
    have hxc := hval c hc
    have hmaj : discreteMaj3 x Fin.elim0 0 = !b := by
      rw [discreteMaj3_apply]
      cases b <;> fin_cases a <;> fin_cases c <;> simp_all
    have hx' : discreteMaj3 x Fin.elim0 0 = b := hx
    rw [hx'] at hmaj
    cases b <;> cases hmaj
  have hcard_le : ∀ S : Set (Fin 3 → Fin 1 → Bool),
      (∃ u₀ : ↥U → Fin 1 → Bool, u₀ ∉ U.restrict '' S) →
      ((U.restrict '' S).ncard : ℝ) ≤ (1 / 2 + (1 / 3 : ℝ)) * ((2 ^ 1 : ℕ) : ℝ) ^ 2 := by
    rintro S ⟨u₀, hu₀⟩
    have hsub : (U.restrict '' S).toFinset ⊆ Finset.univ.erase u₀ := fun u hu ↦
      Finset.mem_erase.mpr ⟨fun heq ↦ hu₀ (heq ▸ (Set.mem_toFinset).mp hu), Finset.mem_univ u⟩
    have hcard : (U.restrict '' S).ncard ≤ 3 := by
      rw [Set.ncard_eq_toFinset_card']
      calc (U.restrict '' S).toFinset.card
          ≤ (Finset.univ.erase u₀).card := Finset.card_le_card hsub
        _ = 3 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ u₀), Finset.card_univ,
              Fintype.card_fun, Fintype.card_coe, hU]
            simp
    have hreal : ((U.restrict '' S).ncard : ℝ) ≤ 3 := by exact_mod_cast hcard
    linarith
  exact ⟨hcard_le A (hsubU false), hcard_le B (hsubU true)⟩

end SeedlessMultimergers

/-! ### Majority partitioning scheme on `[0, 1]^3` -/

section MajorityCube

/-- The 3-dimensional unit cube `[0, 1]^3` in `Fin 3 → ℝ`. -/
@[expose, nolint defsWithUnderscore]
def unitCube3 : Set (Fin 3 → ℝ) :=
  Set.pi Set.univ fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1

/-- Definitional unfolding of `unitCube3`. -/
theorem unitCube3_def :
    unitCube3 = Set.pi Set.univ (fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1) := rfl

/-- Membership characterization for `unitCube3`. -/
@[simp, grind =] theorem mem_unitCube3 {x : Fin 3 → ℝ} :
    x ∈ unitCube3 ↔ ∀ i : Fin 3, x i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [unitCube3, Set.mem_univ_pi]

/-- Continuous 3-coordinate majority indicator function `MAJ₃` on `Fin 3 → ℝ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def maj3 (x : Fin 3 → ℝ) : Bool := by
  classical
  exact decide (2 ≤ (if 1 / 2 < x 0 then (1 : ℕ) else 0) +
    (if 1 / 2 < x 1 then 1 else 0) + (if 1 / 2 < x 2 then 1 else 0))

/-- Definitional unfolding of `maj3`. -/
theorem maj3_def (x : Fin 3 → ℝ) :
    maj3 x = by
      classical
      exact decide (2 ≤ (if 1 / 2 < x 0 then (1 : ℕ) else 0) +
        (if 1 / 2 < x 1 then 1 else 0) + (if 1 / 2 < x 2 then 1 else 0)) := rfl

/-- Characterization of when `maj3 x = true`. -/
@[simp, grind =] theorem maj3_eq_true_iff {x : Fin 3 → ℝ} :
    maj3 x = true ↔
      (1 / 2 < x 0 ∧ 1 / 2 < x 1) ∨
      (1 / 2 < x 1 ∧ 1 / 2 < x 2) ∨
      (1 / 2 < x 0 ∧ 1 / 2 < x 2) := by
  classical
  rw [maj3_def, decide_eq_true_eq]
  by_cases h0 : 1 / 2 < x 0 <;> by_cases h1 : 1 / 2 < x 1 <;> by_cases h2 : 1 / 2 < x 2
  all_goals simp only [one_div] at h0 h1 h2; simp [h0, h1, h2]

/-- Characterization of when `maj3 x = false`. -/
@[simp, grind =] theorem maj3_eq_false_iff {x : Fin 3 → ℝ} :
    maj3 x = false ↔
      (x 0 ≤ 1 / 2 ∧ x 1 ≤ 1 / 2) ∨
      (x 1 ≤ 1 / 2 ∧ x 2 ≤ 1 / 2) ∨
      (x 0 ≤ 1 / 2 ∧ x 2 ≤ 1 / 2) := by
  rw [← Bool.not_eq_true, maj3_eq_true_iff]
  push Not
  constructor <;> rintro h
  · by_cases h0 : x 0 ≤ 1 / 2 <;> by_cases h1 : x 1 ≤ 1 / 2 <;> by_cases h2 : x 2 ≤ 1 / 2 <;>
      simp_all [not_le]
  · rcases h with ⟨h0, h1⟩ | ⟨h1, h2⟩ | ⟨h0, h2⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> intro <;> linarith

/-- Coordinate projection onto the first two coordinates `(x 0, x 1)`. -/
@[expose, nolint defsWithUnderscore]
def projXY (x : Fin 3 → ℝ) : Fin 2 → ℝ := ![x 0, x 1]

/-- Definitional unfolding of `projXY`. -/
theorem projXY_def : projXY = fun x : Fin 3 → ℝ ↦ ![x 0, x 1] := rfl

/-- First coordinate of `projXY`. -/
@[simp, grind =] theorem projXY_apply_zero (x : Fin 3 → ℝ) : projXY x 0 = x 0 := rfl

/-- Second coordinate of `projXY`. -/
@[simp, grind =] theorem projXY_apply_one (x : Fin 3 → ℝ) : projXY x 1 = x 1 := rfl

/-- Coordinate projection onto the last two coordinates `(x 1, x 2)`. -/
@[expose, nolint defsWithUnderscore]
def projYZ (x : Fin 3 → ℝ) : Fin 2 → ℝ := ![x 1, x 2]

/-- Definitional unfolding of `projYZ`. -/
theorem projYZ_def : projYZ = fun x : Fin 3 → ℝ ↦ ![x 1, x 2] := rfl

/-- First coordinate of `projYZ`. -/
@[simp, grind =] theorem projYZ_apply_zero (x : Fin 3 → ℝ) : projYZ x 0 = x 1 := rfl

/-- Second coordinate of `projYZ`. -/
@[simp, grind =] theorem projYZ_apply_one (x : Fin 3 → ℝ) : projYZ x 1 = x 2 := rfl

/-- Coordinate projection onto the outer two coordinates `(x 0, x 2)`. -/
@[expose, nolint defsWithUnderscore]
def projXZ (x : Fin 3 → ℝ) : Fin 2 → ℝ := ![x 0, x 2]

/-- Definitional unfolding of `projXZ`. -/
theorem projXZ_def : projXZ = fun x : Fin 3 → ℝ ↦ ![x 0, x 2] := rfl

/-- First coordinate of `projXZ`. -/
@[simp, grind =] theorem projXZ_apply_zero (x : Fin 3 → ℝ) : projXZ x 0 = x 0 := rfl

/-- Second coordinate of `projXZ`. -/
@[simp, grind =] theorem projXZ_apply_one (x : Fin 3 → ℝ) : projXZ x 1 = x 2 := rfl

/-- Discrete coordinate projection `(x, y, z) ↦ (x, y)` on `Fin N × Fin N × Fin N`. -/
@[expose, nolint defsWithUnderscore]
def dProjXY {N : ℕ} (p : Fin N × Fin N × Fin N) : Fin N × Fin N := (p.1, p.2.1)

/-- Definitional unfolding of `dProjXY`. -/
theorem dProjXY_def {N : ℕ} :
    (dProjXY : Fin N × Fin N × Fin N → Fin N × Fin N) = fun p ↦ (p.1, p.2.1) := rfl

/-- Pointwise evaluation of `dProjXY`. -/
@[simp, grind =] theorem dProjXY_apply {N : ℕ} (p : Fin N × Fin N × Fin N) :
    dProjXY p = (p.1, p.2.1) := rfl

/-- Discrete coordinate projection `(x, y, z) ↦ (y, z)` on `Fin N × Fin N × Fin N`. -/
@[expose, nolint defsWithUnderscore]
def dProjYZ {N : ℕ} (p : Fin N × Fin N × Fin N) : Fin N × Fin N := (p.2.1, p.2.2)

/-- Definitional unfolding of `dProjYZ`. -/
theorem dProjYZ_def {N : ℕ} :
    (dProjYZ : Fin N × Fin N × Fin N → Fin N × Fin N) = fun p ↦ (p.2.1, p.2.2) := rfl

/-- Pointwise evaluation of `dProjYZ`. -/
@[simp, grind =] theorem dProjYZ_apply {N : ℕ} (p : Fin N × Fin N × Fin N) :
    dProjYZ p = (p.2.1, p.2.2) := rfl

/-- Discrete coordinate projection `(x, y, z) ↦ (x, z)` on `Fin N × Fin N × Fin N`. -/
@[expose, nolint defsWithUnderscore]
def dProjXZ {N : ℕ} (p : Fin N × Fin N × Fin N) : Fin N × Fin N := (p.1, p.2.2)

/-- Definitional unfolding of `dProjXZ`. -/
theorem dProjXZ_def {N : ℕ} :
    (dProjXZ : Fin N × Fin N × Fin N → Fin N × Fin N) = fun p ↦ (p.1, p.2.2) := rfl

/-- Pointwise evaluation of `dProjXZ`. -/
@[simp, grind =] theorem dProjXZ_apply {N : ℕ} (p : Fin N × Fin N × Fin N) :
    dProjXZ p = (p.1, p.2.2) := rfl

private def unitCube2 : Set (Fin 2 → ℝ) :=
  Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1

private lemma volume_unitCube2_diff_box {I : Set ℝ} (hI_sub : I ⊆ Set.Icc (0 : ℝ) 1)
    (hI_meas : MeasurableSet I) (hI_vol : MeasureTheory.volume I = ENNReal.ofReal (1 / 2)) :
    MeasureTheory.volume (unitCube2 \ Set.pi Set.univ fun _ : Fin 2 ↦ I) =
      ENNReal.ofReal (3 / 4) := by
  let box : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ : Fin 2 ↦ I
  have hsub : box ⊆ unitCube2 := Set.pi_mono fun _ _ ↦ hI_sub
  have hmeas : MeasurableSet box := MeasurableSet.univ_pi fun _ ↦ hI_meas
  have hbox_vol : MeasureTheory.volume box = ENNReal.ofReal (1 / 4) := by
    rw [MeasureTheory.volume_pi_pi (fun _ : Fin 2 ↦ I), hI_vol, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, sq, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hcube_vol : MeasureTheory.volume unitCube2 = 1 := by
    rw [unitCube2, MeasureTheory.volume_pi_pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1)]
    simp [Real.volume_Icc]
  rw [MeasureTheory.measure_sdiff hsub hmeas.nullMeasurableSet
      (by rw [hbox_vol]; exact ENNReal.ofReal_ne_top),
    hcube_vol, hbox_vol, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
  norm_num

private lemma maj3_projPair_image_eq {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (b : Bool) :
    let proj : (Fin 3 → ℝ) → Fin 2 → ℝ := fun x ↦ ![x i, x j]
    proj '' {x ∈ unitCube3 | maj3 x = b} = unitCube2 \ Set.pi Set.univ
      fun _ : Fin 2 ↦ if b then Set.Icc (0 : ℝ) (1 / 2) else Set.Ioc (1 / 2 : ℝ) 1 := by
  classical
  intro proj
  ext u
  cases b
  · simp only [Set.mem_image, Set.mem_ofPred_eq, mem_unitCube3, maj3_eq_false_iff,
      Set.mem_sdiff, unitCube2, Set.mem_pi, Set.mem_univ, forall_const, Bool.false_eq_true,
      ↓reduceIte, not_forall, not_and, Set.mem_Ioc, Set.mem_Icc]
    constructor
    · rintro ⟨x, ⟨hx, hmaj⟩, rfl⟩
      refine ⟨fun r ↦ by fin_cases r <;> exact hx _, ?_⟩
      by_contra hgt
      push Not at hgt
      have hi : 1 / 2 < x i := (hgt 0).1
      have hj : 1 / 2 < x j := (hgt 1).1
      rcases hmaj with ⟨h0, h1⟩ | ⟨h1, h2⟩ | ⟨h0, h2⟩ <;>
        fin_cases i <;> fin_cases j <;> simp_all <;> linarith
    · rintro ⟨hu, hnot⟩
      let x : Fin 3 → ℝ := fun r ↦ if r = i then u 0 else if r = j then u 1 else 0
      refine ⟨x, ⟨fun r ↦ ?_, ?_⟩, ?_⟩
      · by_cases hri : r = i
        · simpa [x, hri] using hu 0
        · by_cases hrj : r = j
          · simpa [x, hri, hrj, hij.symm] using hu 1
          · simp [x, hri, hrj]
      · have hle_or : x i ≤ 1 / 2 ∨ x j ≤ 1 / 2 := by
          obtain ⟨r, hr⟩ := hnot
          fin_cases r
          · left; simp only [x, ↓reduceIte]
            by_contra hlt; push Not at hlt
            exact (hr hlt) (hu 0).2
          · right; simp only [x, hij.symm, ↓reduceIte]
            by_contra hlt; push Not at hlt
            exact (hr hlt) (hu 1).2
        have hxk : x k ≤ 1 / 2 := by simp [x, hik.symm, hjk.symm]
        rcases hle_or with hxi | hxj
        · fin_cases i <;> fin_cases k <;> simp_all
        · fin_cases j <;> fin_cases k <;> simp_all
      · ext r; fin_cases r <;> simp [proj, x, hij.symm]
  · simp only [Set.mem_image, Set.mem_ofPred_eq, mem_unitCube3, maj3_eq_true_iff,
      Set.mem_sdiff, unitCube2, Set.mem_pi, Set.mem_univ, forall_const, ↓reduceIte,
      Set.mem_Icc, not_forall, not_and, not_le]
    constructor
    · rintro ⟨x, ⟨hx, hmaj⟩, rfl⟩
      refine ⟨fun r ↦ by fin_cases r <;> exact hx _, ?_⟩
      by_contra hle
      push Not at hle
      have hi : x i ≤ 1 / 2 := (hle 0).2
      have hj : x j ≤ 1 / 2 := (hle 1).2
      rcases hmaj with ⟨h0, h1⟩ | ⟨h1, h2⟩ | ⟨h0, h2⟩ <;>
        fin_cases i <;> fin_cases j <;> simp_all <;> linarith
    · rintro ⟨hu, hnot⟩
      let x : Fin 3 → ℝ := fun r ↦ if r = i then u 0 else if r = j then u 1 else 1
      refine ⟨x, ⟨fun r ↦ ?_, ?_⟩, ?_⟩
      · by_cases hri : r = i
        · simpa [x, hri] using hu 0
        · by_cases hrj : r = j
          · simpa [x, hri, hrj, hij.symm] using hu 1
          · simp [x, hri, hrj]
      · have hgt_or : 1 / 2 < x i ∨ 1 / 2 < x j := by
          obtain ⟨r, hr⟩ := hnot
          fin_cases r
          · left; simpa [x] using hr (hu 0).1
          · right; simpa [x, hij.symm] using hr (hu 1).1
        have hxk : 1 / 2 < x k := by simp [x, hik.symm, hjk.symm]; norm_num
        rcases hgt_or with hxi | hxj
        · fin_cases i <;> fin_cases k <;> simp_all
        · fin_cases j <;> fin_cases k <;> simp_all
      · ext r; fin_cases r <;> simp [proj, x, hij.symm]

/-- Lemma 3 (`projpart.tex`, lines 134–137, exact volume): every 2-dimensional projection of each
part of the majority partition `{x ∈ unitCube3 | maj3 x = b}` has Lebesgue measure `3 / 4`. -/
theorem maj3_proj_volume_eq (b : Bool) :
    MeasureTheory.volume (projXY '' {x ∈ unitCube3 | maj3 x = b}) = ENNReal.ofReal (3 / 4) ∧
    MeasureTheory.volume (projYZ '' {x ∈ unitCube3 | maj3 x = b}) = ENNReal.ofReal (3 / 4) ∧
    MeasureTheory.volume (projXZ '' {x ∈ unitCube3 | maj3 x = b}) = ENNReal.ofReal (3 / 4) := by
  have hvol : MeasureTheory.volume (unitCube2 \ Set.pi Set.univ fun _ : Fin 2 ↦
      if b then Set.Icc (0 : ℝ) (1 / 2) else Set.Ioc (1 / 2 : ℝ) 1) = ENNReal.ofReal (3 / 4) := by
    cases b
    · refine volume_unitCube2_diff_box (fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩) measurableSet_Ioc ?_
      simp only [Bool.false_eq_true, ↓reduceIte]; rw [Real.volume_Ioc]; norm_num
    · refine volume_unitCube2_diff_box (fun t ht ↦ ⟨ht.1, by linarith [ht.2]⟩) measurableSet_Icc ?_
      simp only [↓reduceIte]; rw [Real.volume_Icc]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [show projXY = fun x : Fin 3 → ℝ ↦ ![x 0, x 1] from rfl,
      maj3_projPair_image_eq (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
        (by decide : (1 : Fin 3) ≠ 2) b, hvol]
  · rw [show projYZ = fun x : Fin 3 → ℝ ↦ ![x 1, x 2] from rfl,
      maj3_projPair_image_eq (by decide : (1 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 0)
        (by decide : (2 : Fin 3) ≠ 0) b, hvol]
  · rw [show projXZ = fun x : Fin 3 → ℝ ↦ ![x 0, x 2] from rfl,
      maj3_projPair_image_eq (by decide : (0 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 1)
        (by decide : (2 : Fin 3) ≠ 1) b, hvol]

/-- Lemma 3 (`projpart.tex`, lines 134–137, upper bound): every 2-dimensional projection of each
part of the majority partition `{x ∈ unitCube3 | maj3 x = b}` has Lebesgue measure at most `3 / 4`.
-/
theorem maj3_proj_volume_le (b : Bool) :
    MeasureTheory.volume (projXY '' {x ∈ unitCube3 | maj3 x = b}) ≤ ENNReal.ofReal (3 / 4) ∧
    MeasureTheory.volume (projYZ '' {x ∈ unitCube3 | maj3 x = b}) ≤ ENNReal.ofReal (3 / 4) ∧
    MeasureTheory.volume (projXZ '' {x ∈ unitCube3 | maj3 x = b}) ≤ ENNReal.ofReal (3 / 4) :=
  let ⟨h1, h2, h3⟩ := maj3_proj_volume_eq b
  ⟨h1.le, h2.le, h3.le⟩

end MajorityCube

/-! ### 2-part cube projection lower bound and open-cover corollary -/

section CubeProjectionLowerBound

private lemma am_gm_slice_sum_le {N a b : ℕ} (ha : a ≤ N) (hb : b ≤ N)
    (hprod : (1 / 4 : ℝ) * (N : ℝ) ^ 2 ≤ ((N - a : ℕ) : ℝ) * ((N - b : ℕ) : ℝ)) :
    a + b ≤ N := by
  have haR : (a : ℝ) ≤ N := by exact_mod_cast ha
  have hbR : (b : ℝ) ≤ N := by exact_mod_cast hb
  rw [Nat.cast_sub ha, Nat.cast_sub hb] at hprod
  have hsq : ((N : ℝ) - a + ((N : ℝ) - b)) ^ 2 ≥ (N : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (((N : ℝ) - a) - ((N : ℝ) - b))]
  have hsumR : (a : ℝ) + b ≤ N := by
    by_contra hgt
    push Not at hgt
    have h1 : (N : ℝ) - a + ((N : ℝ) - b) < N := by linarith
    have h2 : 0 ≤ (N : ℝ) - a + ((N : ℝ) - b) := by linarith
    nlinarith
  exact_mod_cast hsumR

/-- Theorem 6 (`projpart.tex`, lines 242–249): for any 2-partition `(A, B)` of
`Fin N × Fin N × Fin N`, at least one of the six 2-dimensional axis-parallel projections of `A` and
`B` has cardinality at least `(3 / 4) * N ^ 2`. -/
theorem two_part_cube_proj_ge {N : ℕ} {A B : Set (Fin N × Fin N × Fin N)}
    (hcov : A ∪ B = Set.univ) (hdisj : Disjoint A B) :
    (3 / 4 : ℝ) * (N : ℝ) ^ 2 ≤ ((dProjXY '' A).ncard : ℝ) ∨
    (3 / 4 : ℝ) * (N : ℝ) ^ 2 ≤ ((dProjYZ '' A).ncard : ℝ) ∨
    (3 / 4 : ℝ) * (N : ℝ) ^ 2 ≤ ((dProjXZ '' A).ncard : ℝ) ∨
    (3 / 4 : ℝ) * (N : ℝ) ^ 2 ≤ ((dProjXY '' B).ncard : ℝ) ∨
    (3 / 4 : ℝ) * (N : ℝ) ^ 2 ≤ ((dProjYZ '' B).ncard : ℝ) ∨
    (3 / 4 : ℝ) * (N : ℝ) ^ 2 ≤ ((dProjXZ '' B).ncard : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · left; simp
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hXYA, hYZA, hXZA, hXYB, hYZB, hXZB⟩
  let aX : Fin N → Finset (Fin N) := fun z ↦ Finset.univ.filter fun x ↦ ∀ y : Fin N, (x, y, z) ∈ A
  let bX : Fin N → Finset (Fin N) := fun z ↦ Finset.univ.filter fun x ↦ ∀ y : Fin N, (x, y, z) ∈ B
  let aY : Fin N → Finset (Fin N) := fun z ↦ Finset.univ.filter fun y ↦ ∀ x : Fin N, (x, y, z) ∈ A
  let bY : Fin N → Finset (Fin N) := fun z ↦ Finset.univ.filter fun y ↦ ∀ x : Fin N, (x, y, z) ∈ B
  have hdisj_X : ∀ z, Disjoint (aX z) (bX z) := fun z ↦
    Finset.disjoint_left.mpr fun x h1 h2 ↦
      Set.disjoint_left.mp hdisj ((Finset.mem_filter.mp h1).2 ⟨0, hN⟩)
        ((Finset.mem_filter.mp h2).2 ⟨0, hN⟩)
  have hdisj_Y : ∀ z, Disjoint (aY z) (bY z) := fun z ↦
    Finset.disjoint_left.mpr fun y h1 h2 ↦
      Set.disjoint_left.mp hdisj ((Finset.mem_filter.mp h1).2 ⟨0, hN⟩)
        ((Finset.mem_filter.mp h2).2 ⟨0, hN⟩)
  have hXY_bound : ∀ (S : Set (Fin N × Fin N × Fin N))
      (fX fY : Fin N → Finset (Fin N)),
      (∀ z x, x ∈ fX z ↔ ∀ y : Fin N, (x, y, z) ∈ S) →
      (∀ z y, y ∈ fY z ↔ ∀ x : Fin N, (x, y, z) ∈ S) →
      ((dProjXY '' S).ncard : ℝ) < (3 / 4 : ℝ) * (N : ℝ) ^ 2 →
      ∀ z, (fX z).card + (fY z).card ≤ N := by
    intro S fX fY hfX hfY hlt z
    have hsub : ((fX z)ᶜ ×ˢ (fY z)ᶜ)ᶜ ⊆ (dProjXY '' S).toFinset := by
      intro p hp
      rw [Finset.mem_compl, Finset.mem_product, not_and_or, Finset.mem_compl, Finset.mem_compl,
        not_not, not_not] at hp
      rw [Set.mem_toFinset]
      rcases hp with hpx | hpy
      · exact ⟨(p.1, p.2, z), (hfX z p.1).mp hpx p.2, rfl⟩
      · exact ⟨(p.1, p.2, z), (hfY z p.2).mp hpy p.1, rfl⟩
    have hcard_compl : ((fX z)ᶜ ×ˢ (fY z)ᶜ).card = (N - (fX z).card) * (N - (fY z).card) := by
      rw [Finset.card_product, Finset.card_compl, Finset.card_compl, Fintype.card_fin]
    have hcard_le : N * N - (N - (fX z).card) * (N - (fY z).card) ≤ (dProjXY '' S).ncard := by
      rw [Set.ncard_eq_toFinset_card']
      calc N * N - (N - (fX z).card) * (N - (fY z).card)
          = ((fX z)ᶜ ×ˢ (fY z)ᶜ)ᶜ.card := by
            rw [Finset.card_compl, Fintype.card_prod, Fintype.card_fin, hcard_compl]
        _ ≤ (dProjXY '' S).toFinset.card := Finset.card_le_card hsub
    have hsub_le : (N - (fX z).card) * (N - (fY z).card) ≤ N * N :=
      Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
    have hreal : (N : ℝ) ^ 2 - ((N - (fX z).card : ℕ) : ℝ) * ((N - (fY z).card : ℕ) : ℝ) ≤
        ((dProjXY '' S).ncard : ℝ) := by
      have hcast : ((N * N - (N - (fX z).card) * (N - (fY z).card) : ℕ) : ℝ) ≤
          ((dProjXY '' S).ncard : ℝ) := by exact_mod_cast hcard_le
      rwa [Nat.cast_sub hsub_le, Nat.cast_mul, ← sq, Nat.cast_mul] at hcast
    refine am_gm_slice_sum_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin N))
      ((Finset.card_le_univ _).trans_eq (Fintype.card_fin N)) (by linarith)
  have hAA : ∀ z, (aX z).card + (aY z).card ≤ N :=
    hXY_bound A aX aY (fun z x ↦ by simp [aX]) (fun z y ↦ by simp [aY]) hXYA
  have hBB : ∀ z, (bX z).card + (bY z).card ≤ N :=
    hXY_bound B bX bY (fun z x ↦ by simp [bX]) (fun z y ↦ by simp [bY]) hXYB
  have hAX_BY : ∀ z, (aX z).card = 0 ∨ (bY z).card = 0 := fun z ↦ by
    by_contra hne; push Not at hne
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne.1)
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne.2)
    exact Set.disjoint_left.mp hdisj ((Finset.mem_filter.mp hx).2 y)
      ((Finset.mem_filter.mp hy).2 x)
  have hAY_BX : ∀ z, (aY z).card = 0 ∨ (bX z).card = 0 := fun z ↦ by
    by_contra hne; push Not at hne
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne.1)
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne.2)
    exact Set.disjoint_left.mp hdisj ((Finset.mem_filter.mp hy).2 x)
      ((Finset.mem_filter.mp hx).2 y)
  have hslice : ∀ z, (aX z).card + (bX z).card + (aY z).card + (bY z).card ≤ N := fun z ↦ by
    have hABX : (aX z).card + (bX z).card ≤ N := by
      rw [← Finset.card_union_of_disjoint (hdisj_X z)]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
    have hABY : (aY z).card + (bY z).card ≤ N := by
      rw [← Finset.card_union_of_disjoint (hdisj_Y z)]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
    have ha := hAA z; have hb := hBB z
    rcases hAX_BY z with h0 | h0 <;> rcases hAY_BX z with h1 | h1 <;> omega
  have htotal : (∑ z : Fin N, (aX z).card) + (∑ z : Fin N, (bX z).card) +
      (∑ z : Fin N, (aY z).card) + (∑ z : Fin N, (bY z).card) ≤ N * N := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact (Finset.sum_le_sum fun z _ ↦ hslice z).trans_eq (by simp [smul_eq_mul])
  have hcompl_eq : ∀ (f : Fin N → Finset (Fin N)) (proj : Fin N × Fin N × Fin N → Fin N × Fin N)
      (S : Set (Fin N × Fin N × Fin N)),
      (∀ p : Fin N × Fin N, p ∉ proj '' S ↔ p.1 ∈ f p.2) →
      (proj '' S).ncard + ∑ z : Fin N, (f z).card = N * N := by
    intro f proj S hiff
    have hset : (proj '' S).toFinset =
        (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 ∈ f p.2)ᶜ := by
      ext p
      simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset]
      exact not_not.symm.trans (Iff.not (hiff p))
    have hsum : (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 ∈ f p.2).card =
        ∑ z : Fin N, (f z).card := by
      calc (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 ∈ f p.2).card
          = ∑ p : Fin N × Fin N, if p.1 ∈ f p.2 then 1 else 0 := Finset.card_filter _ _
        _ = ∑ z : Fin N, ∑ x : Fin N, if x ∈ f z then 1 else 0 := by
            rw [Fintype.sum_prod_type, Finset.sum_comm]
        _ = ∑ z : Fin N, (f z).card := by simp
    rw [Set.ncard_eq_toFinset_card', hset, Finset.card_compl, Fintype.card_prod,
      Fintype.card_fin, hsum, Nat.sub_add_cancel]
    calc ∑ z : Fin N, (f z).card ≤ ∑ _z : Fin N, N :=
          Finset.sum_le_sum fun z _ ↦ (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
      _ = N * N := by simp [smul_eq_mul]
  have hmemB : ∀ p, p ∈ B ↔ p ∉ A := fun p ↦
    ⟨fun hB hA ↦ Set.disjoint_left.mp hdisj hA hB,
     fun hA ↦ (Set.mem_union _ _ _ |>.mp (hcov ▸ Set.mem_univ p)).resolve_left hA⟩
  have hmemA : ∀ p, p ∈ A ↔ p ∉ B := fun p ↦ ⟨fun hA hB ↦ (hmemB p).mp hB hA,
    fun hB ↦ not_not.mp fun hA ↦ hB ((hmemB p).mpr hA)⟩
  have hXZB_eq := hcompl_eq aX dProjXZ B fun p ↦ by
    simp only [dProjXZ_apply, Set.mem_image, not_exists, not_and, Prod.forall, aX,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h y ↦ (hmemA _).mpr fun hy ↦ h p.1 y p.2 hy (Prod.ext rfl rfl),
      fun h x y z hB heq ↦ (hmemA _).mp (h y) ((Prod.ext (congrArg Prod.fst heq)
        (congrArg Prod.snd heq)) ▸ hB)⟩
  have hXZA_eq := hcompl_eq bX dProjXZ A fun p ↦ by
    simp only [dProjXZ_apply, Set.mem_image, not_exists, not_and, Prod.forall, bX,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h y ↦ (hmemB _).mpr fun hy ↦ h p.1 y p.2 hy (Prod.ext rfl rfl),
      fun h x y z hA heq ↦ (hmemB _).mp (h y) ((Prod.ext (congrArg Prod.fst heq)
        (congrArg Prod.snd heq)) ▸ hA)⟩
  have hYZB_eq := hcompl_eq aY dProjYZ B fun p ↦ by
    simp only [dProjYZ_apply, Set.mem_image, not_exists, not_and, Prod.forall, aY,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h x ↦ (hmemA _).mpr fun hx ↦ h x p.1 p.2 hx (Prod.ext rfl rfl),
      fun h x y z hB heq ↦ (hmemA _).mp (h x) ((Prod.ext (congrArg Prod.fst heq)
        (congrArg Prod.snd heq)) ▸ hB)⟩
  have hYZA_eq := hcompl_eq bY dProjYZ A fun p ↦ by
    simp only [dProjYZ_apply, Set.mem_image, not_exists, not_and, Prod.forall, bY,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h x ↦ (hmemB _).mpr fun hx ↦ h x p.1 p.2 hx (Prod.ext rfl rfl),
      fun h x y z hA heq ↦ (hmemB _).mp (h x) ((Prod.ext (congrArg Prod.fst heq)
        (congrArg Prod.snd heq)) ▸ hA)⟩
  have htotR : ((∑ z : Fin N, (aX z).card : ℕ) : ℝ) + ((∑ z : Fin N, (bX z).card : ℕ) : ℝ) +
      ((∑ z : Fin N, (aY z).card : ℕ) : ℝ) +
      ((∑ z : Fin N, (bY z).card : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
    exact_mod_cast htotal.trans_eq (by ring)
  have hXZB_R : ((dProjXZ '' B).ncard : ℝ) +
      ((∑ z : Fin N, (aX z).card : ℕ) : ℝ) = (N : ℝ) ^ 2 := by
    exact_mod_cast hXZB_eq.trans (by ring)
  have hXZA_R : ((dProjXZ '' A).ncard : ℝ) +
      ((∑ z : Fin N, (bX z).card : ℕ) : ℝ) = (N : ℝ) ^ 2 := by
    exact_mod_cast hXZA_eq.trans (by ring)
  have hYZB_R : ((dProjYZ '' B).ncard : ℝ) +
      ((∑ z : Fin N, (aY z).card : ℕ) : ℝ) = (N : ℝ) ^ 2 := by
    exact_mod_cast hYZB_eq.trans (by ring)
  have hYZA_R : ((dProjYZ '' A).ncard : ℝ) +
      ((∑ z : Fin N, (bY z).card : ℕ) : ℝ) = (N : ℝ) ^ 2 := by
    exact_mod_cast hYZA_eq.trans (by ring)
  linarith

private def coord3 {N : ℕ} (p : Fin N × Fin N × Fin N) : Fin 3 → ℕ :=
  ![p.1.1, p.2.1.1, p.2.2.1]

private def coord2 {N : ℕ} (q : Fin N × Fin N) : Fin 2 → ℕ :=
  ![q.1.1, q.2.1]

private noncomputable def subcube3 (N : ℕ) (p : Fin N × Fin N × Fin N) : Set (Fin 3 → ℝ) :=
  Set.pi Set.univ fun r ↦ Set.Ico ((coord3 p r : ℝ) / N) (((coord3 p r : ℝ) + 1) / N)

private noncomputable def square2 (N : ℕ) (q : Fin N × Fin N) : Set (Fin 2 → ℝ) :=
  Set.pi Set.univ fun r ↦ Set.Ico ((coord2 q r : ℝ) / N) (((coord2 q r : ℝ) + 1) / N)

private lemma subcube3_subset_unitCube3 {N : ℕ} (hN : 0 < N) (p : Fin N × Fin N × Fin N) :
    subcube3 N p ⊆ unitCube3 := by
  intro x hx
  rw [mem_unitCube3]
  intro r
  have hr := hx r (Set.mem_univ r)
  have hlt : coord3 p r < N := by fin_cases r <;> simp [coord3]
  have hle : ((coord3 p r : ℝ) + 1) ≤ N := by exact_mod_cast hlt
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨?_, ?_⟩
  · exact le_trans (div_nonneg (Nat.cast_nonneg _) hNpos.le) hr.1
  · exact hr.2.le.trans ((div_le_one hNpos).mpr hle)

private lemma volume_proj_ge_of_discrete {N : ℕ} (hN : 0 < N) (S : Set (Fin 3 → ℝ))
    (S_N : Set (Fin N × Fin N × Fin N)) (proj : (Fin 3 → ℝ) → Fin 2 → ℝ)
    (dProj : Fin N × Fin N × Fin N → Fin N × Fin N)
    (hcover : ∀ p ∈ S_N, subcube3 N p ⊆ S)
    (hproj : ∀ p, square2 N (dProj p) ⊆ proj '' subcube3 N p)
    (hcard : (3 / 4 : ℝ) * (N : ℝ) ^ 2 ≤ ((dProj '' S_N).ncard : ℝ)) :
    ENNReal.ofReal (3 / 4) ≤ MeasureTheory.volume (proj '' S) := by
  classical
  let T : Finset (Fin N × Fin N) := (dProj '' S_N).toFinset
  have hsub : (⋃ q ∈ T, square2 N q) ⊆ proj '' S := by
    intro u hu
    simp only [Set.mem_iUnion, exists_prop, T, Set.mem_toFinset] at hu
    obtain ⟨q, ⟨p, hp, rfl⟩, hqu⟩ := hu
    obtain ⟨x, hx, rfl⟩ := hproj p hqu
    exact ⟨x, hcover p hp hx, rfl⟩
  have hdisj : Set.PairwiseDisjoint (↑T : Set (Fin N × Fin N)) (square2 N) := by
    intro q₁ _ q₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro u hu₁ hu₂
    have hcoord : ∃ r : Fin 2, coord2 q₁ r ≠ coord2 q₂ r := by
      by_contra h; push Not at h
      exact hne (Prod.ext (Fin.ext (h 0)) (Fin.ext (h 1)))
    obtain ⟨r, hr⟩ := hcoord
    have h1 := hu₁ r (Set.mem_univ r)
    have h2 := hu₂ r (Set.mem_univ r)
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rcases lt_or_gt_of_ne hr with hlt | hlt
    · have hle : ((coord2 q₁ r : ℝ) + 1) / N ≤ (coord2 q₂ r : ℝ) / N :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hNpos.le
      linarith [h1.2, h2.1]
    · have hle : ((coord2 q₂ r : ℝ) + 1) / N ≤ (coord2 q₁ r : ℝ) / N :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hNpos.le
      linarith [h2.2, h1.1]
  have hmeas : ∀ q ∈ T, MeasurableSet (square2 N q) := fun _ _ ↦
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hvol_sq : ∀ q : Fin N × Fin N,
      MeasureTheory.volume (square2 N q) = ENNReal.ofReal (1 / (N : ℝ) ^ 2) := fun q ↦ by
    rw [square2, MeasureTheory.volume_pi_pi]
    have hcoord_vol : ∀ r : Fin 2,
        MeasureTheory.volume (Set.Ico ((coord2 q r : ℝ) / N) (((coord2 q r : ℝ) + 1) / N)) =
          ENNReal.ofReal (1 / (N : ℝ)) := fun r ↦ by
      rw [Real.volume_Ico,
        show ((coord2 q r : ℝ) + 1) / N - (coord2 q r : ℝ) / N = 1 / (N : ℝ) by ring]
    simp_rw [hcoord_vol, Finset.prod_const, Finset.card_univ, Fintype.card_fin, sq,
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / N), one_div_mul_one_div]
  calc ENNReal.ofReal (3 / 4)
      ≤ ENNReal.ofReal ((T.card : ℝ) / (N : ℝ) ^ 2) := by
        apply ENNReal.ofReal_le_ofReal
        have hN2pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
        rw [le_div_iff₀ hN2pos]
        simpa [T, Set.ncard_eq_toFinset_card'] using hcard
    _ = (T.card : ℝ≥0∞) * ENNReal.ofReal (1 / (N : ℝ) ^ 2) := by
        rw [div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          one_div]
    _ = ∑ q ∈ T, MeasureTheory.volume (square2 N q) := by
        simp_rw [hvol_sq, Finset.sum_const, nsmul_eq_mul]
    _ = MeasureTheory.volume (⋃ q ∈ T, square2 N q) :=
        (MeasureTheory.measure_biUnion_finset hdisj hmeas).symm
    _ ≤ MeasureTheory.volume (proj '' S) := MeasureTheory.measure_mono hsub

/-- Open-cover corollary of Theorem 6 (Corollary 1, `projpart.tex`, lines 324–328): for any open
cover `(A, B)` of `unitCube3`, at least one of the six 2-dimensional projections of `A` and `B` has
Lebesgue measure at least `3 / 4`. -/
theorem open_cover_two_part_cube_proj {A B : Set ↥unitCube3}
    (hA : IsOpen A) (hB : IsOpen B) (hcov : A ∪ B = Set.univ) :
    ENNReal.ofReal (3 / 4) ≤ MeasureTheory.volume (projXY '' (Subtype.val '' A)) ∨
    ENNReal.ofReal (3 / 4) ≤ MeasureTheory.volume (projYZ '' (Subtype.val '' A)) ∨
    ENNReal.ofReal (3 / 4) ≤ MeasureTheory.volume (projXZ '' (Subtype.val '' A)) ∨
    ENNReal.ofReal (3 / 4) ≤ MeasureTheory.volume (projXY '' (Subtype.val '' B)) ∨
    ENNReal.ofReal (3 / 4) ≤ MeasureTheory.volume (projYZ '' (Subtype.val '' B)) ∨
    ENNReal.ofReal (3 / 4) ≤ MeasureTheory.volume (projXZ '' (Subtype.val '' B)) := by
  have hcomp_cube : IsCompact unitCube3 := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have _ : CompactSpace ↥unitCube3 := isCompact_iff_compactSpace.mp hcomp_cube
  let U : Bool → Set ↥unitCube3 := fun b ↦ cond b B A
  have hU_open : ∀ b, IsOpen (U b) := fun b ↦ by cases b <;> assumption
  have hU_cov : (Set.univ : Set ↥unitCube3) ⊆ ⋃ b, U b := fun x _ ↦ by
    rcases Set.mem_union _ _ _ |>.mp (hcov ▸ Set.mem_univ x) with hxA | hxB
    · exact Set.mem_iUnion.mpr ⟨false, hxA⟩
    · exact Set.mem_iUnion.mpr ⟨true, hxB⟩
  obtain ⟨δ, hδpos, hlebesgue⟩ := lebesgue_number_lemma_of_metric isCompact_univ hU_open hU_cov
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδpos
  let N : ℕ := n + 1
  have hNpos : 0 < N := Nat.succ_pos n
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hδN : (1 : ℝ) / N < δ := by simpa [N, Nat.cast_add_one] using hn
  have hcube_sub : ∀ p : Fin N × Fin N × Fin N,
      subcube3 N p ⊆ Subtype.val '' A ∨ subcube3 N p ⊆ Subtype.val '' B := fun p ↦ by
    let m : Fin 3 → ℝ := fun r ↦ ((coord3 p r : ℝ) + 1 / 2) / N
    have hm_sub : m ∈ subcube3 N p := fun r _ ↦ by
      refine ⟨div_le_div_of_nonneg_right (by linarith) hNreal.le,
        div_lt_div_of_pos_right (by linarith) hNreal⟩
    have hm_cube : m ∈ unitCube3 := subcube3_subset_unitCube3 hNpos p hm_sub
    obtain ⟨b, hb⟩ := hlebesgue ⟨m, hm_cube⟩ (Set.mem_univ _)
    have hball : subcube3 N p ⊆ Subtype.val '' U b := fun x hx ↦ by
      have hx_cube : x ∈ unitCube3 := subcube3_subset_unitCube3 hNpos p hx
      have hdist : dist (⟨x, hx_cube⟩ : ↥unitCube3) ⟨m, hm_cube⟩ < δ := by
        rw [Subtype.dist_eq, dist_pi_lt_iff hδpos]
        intro r
        have hr := hx r (Set.mem_univ r)
        have h1 : (coord3 p r : ℝ) / N - m r ≤ x r - m r := sub_le_sub_right hr.1 _
        have h2 : x r - m r < ((coord3 p r : ℝ) + 1) / N - m r := sub_lt_sub_right hr.2 _
        have hlow : (coord3 p r : ℝ) / N - m r = -((1 / 2 : ℝ) / N) := by simp only [m]; ring
        have hhigh : ((coord3 p r : ℝ) + 1) / N - m r = (1 / 2 : ℝ) / N := by simp only [m]; ring
        have habs : |x r - m r| ≤ (1 / 2 : ℝ) / N := abs_le.mpr ⟨by linarith, by linarith⟩
        have hhalf : (1 / 2 : ℝ) / N < 1 / N :=
          div_lt_div_of_pos_right (by norm_num) hNreal
        rw [Real.dist_eq]
        exact habs.trans_lt (hhalf.trans hδN)
      exact ⟨⟨x, hx_cube⟩, hb hdist, rfl⟩
    cases b
    · left; simpa [U] using hball
    · right; simpa [U] using hball
  let A_N : Set (Fin N × Fin N × Fin N) := {p | subcube3 N p ⊆ Subtype.val '' A}
  let B_N : Set (Fin N × Fin N × Fin N) := A_Nᶜ
  have hcov_N : A_N ∪ B_N = Set.univ := Set.union_compl_self A_N
  have hdisj_N : Disjoint A_N B_N := disjoint_compl_right
  have hcover_A : ∀ p ∈ A_N, subcube3 N p ⊆ Subtype.val '' A := fun _ hp ↦ hp
  have hcover_B : ∀ p ∈ B_N, subcube3 N p ⊆ Subtype.val '' B := fun p hp ↦
    (hcube_sub p).resolve_left hp
  have hprojXY : ∀ p, square2 N (dProjXY p) ⊆ projXY '' subcube3 N p := fun p u hu ↦ by
    refine ⟨![u 0, u 1, (p.2.2.1 : ℝ) / N], fun r _ ↦ ?_, by ext r; fin_cases r <;> rfl⟩
    fin_cases r
    · simpa [coord3, coord2] using hu 0 (Set.mem_univ 0)
    · simpa [coord3, coord2] using hu 1 (Set.mem_univ 1)
    · exact ⟨le_rfl, div_lt_div_of_pos_right (by simp [coord3]) hNreal⟩
  have hprojYZ : ∀ p, square2 N (dProjYZ p) ⊆ projYZ '' subcube3 N p := fun p u hu ↦ by
    refine ⟨![(p.1.1 : ℝ) / N, u 0, u 1], fun r _ ↦ ?_, by ext r; fin_cases r <;> rfl⟩
    fin_cases r
    · exact ⟨le_rfl, div_lt_div_of_pos_right (by simp [coord3]) hNreal⟩
    · simpa [coord3, coord2] using hu 0 (Set.mem_univ 0)
    · simpa [coord3, coord2] using hu 1 (Set.mem_univ 1)
  have hprojXZ : ∀ p, square2 N (dProjXZ p) ⊆ projXZ '' subcube3 N p := fun p u hu ↦ by
    refine ⟨![u 0, (p.2.1.1 : ℝ) / N, u 1], fun r _ ↦ ?_, by ext r; fin_cases r <;> rfl⟩
    fin_cases r
    · simpa [coord3, coord2] using hu 0 (Set.mem_univ 0)
    · exact ⟨le_rfl, div_lt_div_of_pos_right (by simp [coord3]) hNreal⟩
    · simpa [coord3, coord2] using hu 1 (Set.mem_univ 1)
  rcases two_part_cube_proj_ge hcov_N hdisj_N with h | h | h | h | h | h
  · exact Or.inl (volume_proj_ge_of_discrete hNpos _ A_N projXY dProjXY hcover_A hprojXY h)
  · exact Or.inr (Or.inl (volume_proj_ge_of_discrete hNpos _ A_N projYZ dProjYZ hcover_A hprojYZ h))
  · exact Or.inr (Or.inr (Or.inl
      (volume_proj_ge_of_discrete hNpos _ A_N projXZ dProjXZ hcover_A hprojXZ h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      (volume_proj_ge_of_discrete hNpos _ B_N projXY dProjXY hcover_B hprojXY h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (volume_proj_ge_of_discrete hNpos _ B_N projYZ dProjYZ hcover_B hprojYZ h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (volume_proj_ge_of_discrete hNpos _ B_N projXZ dProjXZ hcover_B hprojXZ h)))))

end CubeProjectionLowerBound

/-! ### Counterexample to the unrepaired `(1 + ε) / 2` bound in Section 5.2 -/

section ErratumCounterexample

/-- At `n = 1, t = 3, s = 2, ε = 1 / 3`, no 2-partition `(A, B)` of `(Fin 3 → Fin 1 → Bool)`
can keep all 2-dimensional projections bounded by `(1 + 1 / 3) / 2 * (2 ^ 1) ^ 2 = 8 / 3`. -/
theorem not_exists_partition_unrepaired_oneThird :
    ¬ ∃ A B : Set (Fin 3 → Fin 1 → Bool),
      A ∪ B = Set.univ ∧ Disjoint A B ∧
      ∀ U : Finset (Fin 3), U.card = 2 →
        ((U.restrict '' A).ncard : ℝ) ≤ (1 + (1 / 3 : ℝ)) / 2 * ((2 ^ 1 : ℕ) : ℝ) ^ 2 ∧
        ((U.restrict '' B).ncard : ℝ) ≤ (1 + (1 / 3 : ℝ)) / 2 * ((2 ^ 1 : ℕ) : ℝ) ^ 2 := by
  rintro ⟨A, B, hcov, hdisj, hproj⟩
  let toBit : Fin 2 → Fin 1 → Bool := fun i _ ↦ decide (i = 1)
  let eBit : Fin 2 ≃ (Fin 1 → Bool) :=
    { toFun := toBit
      invFun := fun f ↦ if f 0 then 1 else 0
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun f ↦ by ext k; rw [Fin.eq_zero k]; cases hf : f 0 <;> simp [toBit, hf] }
  let e : (Fin 2 × Fin 2 × Fin 2) ≃ (Fin 3 → Fin 1 → Bool) :=
    { toFun := fun p ↦ ![eBit p.1, eBit p.2.1, eBit p.2.2]
      invFun := fun x ↦ (eBit.symm (x 0), eBit.symm (x 1), eBit.symm (x 2))
      left_inv := fun ⟨a, b, c⟩ ↦ by simp
      right_inv := fun x ↦ by ext i; fin_cases i <;> simp }
  let A' : Set (Fin 2 × Fin 2 × Fin 2) := e ⁻¹' A
  let B' : Set (Fin 2 × Fin 2 × Fin 2) := e ⁻¹' B
  have hcov' : A' ∪ B' = Set.univ := by
    ext p; simpa [A', B'] using congrArg (e p ∈ ·) hcov
  have hdisj' : Disjoint A' B' :=
    Set.disjoint_left.mpr fun p h1 h2 ↦ Set.disjoint_left.mp hdisj h1 h2
  have hcard_le_of : ∀ (U : Finset (Fin 3)) (hU : U.card = 2)
      (dProj : Fin 2 × Fin 2 × Fin 2 → Fin 2 × Fin 2)
      (S : Set (Fin 3 → Fin 1 → Bool)) (S' : Set (Fin 2 × Fin 2 × Fin 2))
      (hS' : S' = e ⁻¹' S)
      (hcompat : ∀ p₁ p₂, dProj p₁ = dProj p₂ ↔ U.restrict (e p₁) = U.restrict (e p₂)),
      ((U.restrict '' S).ncard : ℝ) ≤ (1 + (1 / 3 : ℝ)) / 2 * ((2 ^ 1 : ℕ) : ℝ) ^ 2 →
      ((dProj '' S').ncard : ℝ) < (3 / 4 : ℝ) * (2 : ℝ) ^ 2 := by
    intro U _ dProj S S' hS' hcompat hle
    have hinj : (dProj '' S').ncard ≤ (U.restrict '' S).ncard := by
      let f : Fin 2 × Fin 2 → (↥U → Fin 1 → Bool) := fun q ↦
        if h : ∃ p, dProj p = q then U.restrict (e (Classical.choose h)) else fun _ _ ↦ false
      refine Set.ncard_le_ncard_of_injOn f (fun q hq ↦ ?_) (fun q₁ hq₁ q₂ hq₂ hf ↦ ?_)
      · obtain ⟨p, hp, rfl⟩ := hq
        have hex : ∃ p', dProj p' = dProj p := ⟨p, rfl⟩
        have hcomp := (hcompat (Classical.choose hex) p).mp (Classical.choose_spec hex)
        have heS : e p ∈ S := Set.mem_preimage.mp (hS' ▸ hp)
        refine ⟨e p, heS, ?_⟩
        dsimp only [f]
        split_ifs
        exact hcomp.symm
      · obtain ⟨p₁, _, rfl⟩ := hq₁
        obtain ⟨p₂, _, rfl⟩ := hq₂
        have hex₁ : ∃ p', dProj p' = dProj p₁ := ⟨p₁, rfl⟩
        have hex₂ : ∃ p', dProj p' = dProj p₂ := ⟨p₂, rfl⟩
        have hf₁ : f (dProj p₁) = U.restrict (e (Classical.choose hex₁)) := by
          dsimp only [f]; split_ifs; rfl
        have hf₂ : f (dProj p₂) = U.restrict (e (Classical.choose hex₂)) := by
          dsimp only [f]; split_ifs; rfl
        rw [hf₁, hf₂] at hf
        exact (Classical.choose_spec hex₁).symm.trans
          (((hcompat _ _).mpr hf).trans (Classical.choose_spec hex₂))
    have hinjR : ((dProj '' S').ncard : ℝ) ≤ ((U.restrict '' S).ncard : ℝ) := by exact_mod_cast hinj
    linarith
  have hpair_c : ∀ (i j : Fin 3) (dProj : Fin 2 × Fin 2 × Fin 2 → Fin 2 × Fin 2)
      (_ : ∀ p, dProj p = (eBit.symm (e p i), eBit.symm (e p j))),
      ∀ p₁ p₂, dProj p₁ = dProj p₂ ↔ ({i, j} : Finset (Fin 3)).restrict (e p₁) =
        ({i, j} : Finset (Fin 3)).restrict (e p₂) := fun i j dProj hd p₁ p₂ ↦ by
    simp only [hd, Prod.ext_iff, eBit.symm.apply_eq_iff_eq, funext_iff, Finset.restrict_def,
      Subtype.forall, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ r hr ↦ by rcases hr with rfl | rfl <;> [exact h1; exact h2],
      fun h ↦ ⟨h i (Or.inl rfl), h j (Or.inr rfl)⟩⟩
  have hXY_c := hpair_c 0 1 dProjXY fun p ↦ by simp [e]
  have hYZ_c := hpair_c 1 2 dProjYZ fun p ↦ by simp [e]
  have hXZ_c := hpair_c 0 2 dProjXZ fun p ↦ by simp [e]
  have h01 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  have h12 : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
  have h02 : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
  rcases two_part_cube_proj_ge hcov' hdisj' with h | h | h | h | h | h
  · exact not_lt_of_ge h (hcard_le_of {0, 1} h01 dProjXY A A' rfl hXY_c (hproj _ h01).1)
  · exact not_lt_of_ge h (hcard_le_of {1, 2} h12 dProjYZ A A' rfl hYZ_c (hproj _ h12).1)
  · exact not_lt_of_ge h (hcard_le_of {0, 2} h02 dProjXZ A A' rfl hXZ_c (hproj _ h02).1)
  · exact not_lt_of_ge h (hcard_le_of {0, 1} h01 dProjXY B B' rfl hXY_c (hproj _ h01).2)
  · exact not_lt_of_ge h (hcard_le_of {1, 2} h12 dProjYZ B B' rfl hYZ_c (hproj _ h12).2)
  · exact not_lt_of_ge h (hcard_le_of {0, 2} h02 dProjXZ B B' rfl hXZ_c (hproj _ h02).2)

/-- Disproof of the unrepaired `(1 + ε) / 2` biconditional at `n = 1, t = 3, s = 2, ε = 1 / 3`. -/
theorem not_paper_seedless_multimerger_iff_unrepaired :
    ¬ ((∃ E : (Fin 3 → Fin 1 → Bool) → (Fin 0 → Bool) → (Fin 1 → Bool),
          IsStrongExtractingMultimerger (1 / 3 : ℝ) 2 E) ↔
        ∃ A B : Set (Fin 3 → Fin 1 → Bool),
          A ∪ B = Set.univ ∧ Disjoint A B ∧
          ∀ U : Finset (Fin 3), U.card = 2 →
            ((U.restrict '' A).ncard : ℝ) ≤ (1 + (1 / 3 : ℝ)) / 2 * ((2 ^ 1 : ℕ) : ℝ) ^ 2 ∧
            ((U.restrict '' B).ncard : ℝ) ≤ (1 + (1 / 3 : ℝ)) / 2 * ((2 ^ 1 : ℕ) : ℝ) ^ 2) :=
  fun hiff ↦ not_exists_partition_unrepaired_oneThird
    (hiff.mp exists_strongExtractingMultimerger_oneThird_two)

end ErratumCounterexample

end Papers.arxiv_2306_16915
