module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oliver Nash, "Engel's theorem in Mathlib", arXiv:2304.10424 (v1),
https://arxiv.org/abs/2304.10424v1. Original paper copyright (c) 2023 Oliver Nash, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.Algebra.Lie.Engel
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2304_10424.Nilpotency

/-!
# Engel's Theorem, Engelian Lie Algebras, and Lattice Maximality

This module formalizes Section 3.2 (uniform-exponent corollary), Section 4 (Engel's theorem, the
traditional field-coefficient versions (a) and (b), Engelian Lie algebras, passing to the image in
$\mathrm{End}(M)$, and the main subalgebra-enlargement argument), and Section 6 (the weaker
subalgebra lattice maximality condition) of Oliver Nash, *"Engel's theorem in Mathlib"*
(`arXiv:2304.10424v1`).

Every theorem in this module is proved directly along the paper's reasoning chain (iterated Lie
brackets, binomial-theorem nilpotency of $\mathrm{ad}$, lower-central-series induction, and
maximal-Engelian-subalgebra enlargement) rather than delegating to Mathlib's final Engel theorem.

## Main declarations

* `Papers.arxiv_2304_10424.isEngelian_iff_forall_actsNilpotently`: Characterization of
  `LieAlgebra.IsEngelian R L` using `ActsNilpotently`.
* `Papers.arxiv_2304_10424.is_nilpotent_range_to_endomorphism_iff`: A Lie module `M` is
  nilpotent over `L` if and only if it is nilpotent over `(LieModule.toEnd R L M).range`.
* `Papers.arxiv_2304_10424.is_nilpotent_ad_of_is_nilpotent`: In a Lie subalgebra `L'` of an
  associative algebra `A`, any element nilpotent in `A` acts nilpotently on `L'` via
  `LieAlgebra.ad`, proved via the binomial theorem.
* `Papers.arxiv_2304_10424.actsNilpotently_range_toEnd_self`: If `L` acts nilpotently on `M`,
  then `L' = (LieModule.toEnd R L M).range` acts nilpotently on itself.
* `Papers.arxiv_2304_10424.lcs_le_lcs_of_is_nilpotent_span_sup_eq_top`: Key lower central series
  induction step for a Lie algebra decomposed as `(R ∙ x) ⊔ I = ⊤`.
* `Papers.arxiv_2304_10424.isNilpotent_of_isNilpotent_span_sup_eq_top`: Nilpotency over `I` and
  nilpotent action of `x` imply nilpotency over `L` when `(R ∙ x) ⊔ I = ⊤`.
* `Papers.arxiv_2304_10424.engelianSubalgebras`: The set
  `s = {K : LieSubalgebra R L' | LieAlgebra.IsEngelian R K}` of Engelian Lie subalgebras of `L'`.
* `exists_notMem_and_lie_mem_of_isEngelian_ne_top`: Equation (3): for any proper Engelian Lie
  subalgebra `K` of `L'` acting nilpotently on
  itself, there exists `x ∉ K` such that `⁅k, x⁆ ∈ K` for all `k ∈ K`.
* `Papers.arxiv_2304_10424.adjoinNormalizerSubalgebra`: The enlarged Lie subalgebra
  `K' = (R ∙ x) ⊔ K` for an element `x ∈ K.normalizer`.
* `Papers.arxiv_2304_10424.isEngelian_adjoinNormalizerSubalgebra`: If `K` is Engelian and
  `x ∈ K.normalizer`, then `adjoinNormalizerSubalgebra K x hx` is Engelian.
* `Papers.arxiv_2304_10424.exists_gt_mem_engelianSubalgebras`: Any proper Engelian Lie
  subalgebra of `L'` (when `L'` acts nilpotently on itself) is strictly contained in a larger
  Engelian Lie subalgebra.
* `Papers.arxiv_2304_10424.HasSubalgebraMaximalElement`: The Section 6 lattice maximality
  condition that every nonempty set of Lie subalgebras of `L` contains a maximal element.
* `Papers.arxiv_2304_10424.isNilpotent_iff_forall_of_range_hasSubalgebraMaximalElement`: Section
  6 version of Engel's theorem assuming maximality only for the subalgebra lattice of the image
  `L' = (LieModule.toEnd R L M).range`.
* `Papers.arxiv_2304_10424.isEngelian_of_hasSubalgebraMaximalElement`: Section 6 theorem: every
  Lie algebra whose lattice of Lie subalgebras satisfies the maximality property is Engelian.
* `Papers.arxiv_2304_10424.isNilpotent_iff_forall_of_hasSubalgebraMaximalElement`: Section 6
  version of Engel's theorem under `HasSubalgebraMaximalElement R L`.
* `Papers.arxiv_2304_10424.is_engelian_of_is_noetherian`: Every Noetherian Lie algebra is
  Engelian.
* `Papers.arxiv_2304_10424.is_nilpotent_iff_forall`: Engel's theorem for a Lie module `M` over a
  Noetherian Lie algebra `L`.
* `Papers.arxiv_2304_10424.isNilpotent_iff_actsNilpotently`: Engel's theorem restated in terms of
  `ActsNilpotently`.
* `Papers.arxiv_2304_10424.isNilpotent_iff_forall_of_isNoetherian_module`: Engel's theorem for a
  Noetherian Lie module `M` over an arbitrary Lie algebra `L`.
* `Papers.arxiv_2304_10424.forall_exists_pow_toEnd_eq_zero_iff_exists_forall`: Section 3.2
  uniform-exponent corollary for a Noetherian Lie algebra `L`.
* `Papers.arxiv_2304_10424.engel_traditional_part_a`,
  `Papers.arxiv_2304_10424.engel_traditional_part_a_ad`,
  `Papers.arxiv_2304_10424.engel_traditional_part_b_noetherian`,
  `Papers.arxiv_2304_10424.engel_traditional_part_b`,
  `Papers.arxiv_2304_10424.engel_traditional_part_b_apply`: Traditional Engel's theorem, parts
  (a) and (b).

## Source correspondence

* Section 3.2 Corollary (`paper.tex:343–349`):
  `forall_exists_pow_toEnd_eq_zero_iff_exists_forall`.
* Section 4 (`\label{engelSect}`, `paper.tex:351–389`): `is_nilpotent_iff_forall`,
  `isNilpotent_iff_actsNilpotently`, `isNilpotent_lieAlgebra_iff_actsNilpotently`,
  `engel_traditional_part_a`, `engel_traditional_part_a_ad`,
  `engel_traditional_part_b_noetherian`, `engel_traditional_part_b`,
  `engel_traditional_part_b_apply`.
* Section 4.1 (`paper.tex:391–423`): `isEngelian_iff_forall_actsNilpotently`,
  `is_engelian_of_is_noetherian`.
* Section 4.2 (`paper.tex:424–464`): `is_nilpotent_range_to_endomorphism_iff`,
  `is_nilpotent_ad_of_is_nilpotent`, `actsNilpotently_range_toEnd_self`.
* Section 4.3 & Equation (3) (`\label{KxEqn}`, `paper.tex:465–528`): `engelianSubalgebras`,
  `bot_mem_engelianSubalgebras`, `nonempty_engelianSubalgebras`,
  `actsNilpotently_quotient_of_actsNilpotently_self`, `isNilpotent_quotient_of_isEngelian`,
  `lt_normalizer_of_isEngelian_ne_top`, `exists_notMem_and_lie_mem_of_isEngelian_ne_top`,
  `adjoinNormalizerSubalgebra`, `mem_adjoinNormalizerSubalgebra_iff`,
  `lt_adjoinNormalizerSubalgebra`, `exists_ideal_adjoinNormalizerSubalgebra`,
  `lcs_le_lcs_of_is_nilpotent_span_sup_eq_top`, `isNilpotent_of_isNilpotent_span_sup_eq_top`,
  `isEngelian_adjoinNormalizerSubalgebra`, `exists_gt_mem_engelianSubalgebras`.
* Section 6 (`paper.tex:587–591, 608–609`): `HasSubalgebraMaximalElement`,
  `hasSubalgebraMaximalElement_iff_wellFoundedGT`,
  `hasSubalgebraMaximalElement_of_isNoetherian`, `hasSubalgebraMaximalElement_of_surjective`,
  `isNilpotent_iff_forall_of_range_hasSubalgebraMaximalElement`,
  `isEngelian_of_hasSubalgebraMaximalElement`,
  `isNilpotent_iff_forall_of_hasSubalgebraMaximalElement`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_10424

universe u₁ u₂ u₃ u₄

/-! ### Section 4.1: Engelian Lie algebras -/

section Engelian

variable {R : Type u₁} {L : Type u₂} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- A Lie algebra `L` over `R` is Engelian if and only if every Lie module `M` on which `L` acts
nilpotently is a nilpotent Lie module. -/
theorem isEngelian_iff_forall_actsNilpotently :
    LieAlgebra.IsEngelian.{u₁, u₂, u₄} R L ↔
      ∀ (M : Type u₄) [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M],
        ActsNilpotently R L M → LieModule.IsNilpotent L M :=
  Iff.rfl

end Engelian

/-! ### Section 4.2: Passing to the image in `End(M)` -/

section PassingToImage

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type u₁} {L : Type u₂} {M : Type u₄}
variable [CommRing R] [LieRing L] [LieAlgebra R L]
variable [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

private lemma iteratedLie_range_eq :
    ∀ {k : ℕ} (x : Fin k → L) (m : M),
      iteratedLie
        (fun i : Fin k ↦
          (⟨LieModule.toEnd R L M (x i), ⟨x i, rfl⟩⟩ : (LieModule.toEnd R L M).range)) m =
        iteratedLie x m
  | 0, _, _ => rfl
  | _ + 1, x, m => by
    simp only [iteratedLie_succ, iteratedLie_range_eq (fun i ↦ x i.succ) m]
    rfl

/-- Replacing `L` by its image `(LieModule.toEnd R L M).range` inside `Module.End R M` preserves
nilpotency of the Lie module `M`. -/
theorem is_nilpotent_range_to_endomorphism_iff :
    LieModule.IsNilpotent (LieModule.toEnd R L M).range M ↔ LieModule.IsNilpotent L M := by
  rw [isNilpotent_iff_exists_forall_iteratedLie_eq_zero,
    isNilpotent_iff_exists_forall_iteratedLie_eq_zero]
  refine exists_congr fun k ↦ ⟨fun h x m ↦ ?_, fun h y m ↦ ?_⟩
  · rw [← iteratedLie_range_eq (R := R) x m]
    exact h _ m
  · classical
    let x : Fin k → L := fun i ↦ (y i).2.choose
    have hx : (fun i : Fin k ↦
        (⟨LieModule.toEnd R L M (x i), ⟨x i, rfl⟩⟩ : (LieModule.toEnd R L M).range)) = y := by
      funext i
      exact Subtype.ext (y i).2.choose_spec
    rw [← hx, iteratedLie_range_eq (R := R) x m]
    exact h x m

private lemma mulLeft_pow_apply {A : Type*} [Ring A] [Algebra R A] (x a : A) (n : ℕ) :
    ((LinearMap.mulLeft R x) ^ n) a = x ^ n * a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.mulLeft_apply, pow_succ', mul_assoc]

private lemma mulRight_pow_apply {A : Type*} [Ring A] [Algebra R A] (x a : A) (n : ℕ) :
    ((LinearMap.mulRight R x) ^ n) a = a * x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.mulRight_apply, pow_succ, mul_assoc]

private lemma ad_subalgebra_pow_coe {A : Type*} [Ring A] [Algebra R A]
    (L' : LieSubalgebra R A) (x : L') (y : L') (n : ℕ) :
    (((LieAlgebra.ad R L' x) ^ n) y : A) = ((LieAlgebra.ad R A (x : A)) ^ n) (y : A) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ih]
    rfl

/-- If an element `x` of a Lie subalgebra `L'` of an associative `R`-algebra `A` is nilpotent in
`A`, then its adjoint action `LieAlgebra.ad R L' x` on `L'` is nilpotent (proved via the binomial
theorem on `ad_x = mulLeft x - mulRight x`). -/
theorem is_nilpotent_ad_of_is_nilpotent {A : Type*} [Ring A] [Algebra R A]
    {L' : LieSubalgebra R A} {x : L'} (h : _root_.IsNilpotent (x : A)) :
    _root_.IsNilpotent (LieAlgebra.ad R L' x) := by
  obtain ⟨n, hn⟩ := h
  refine ⟨2 * n, LinearMap.ext fun y ↦ Subtype.ext ?_⟩
  rw [LinearMap.zero_apply, ZeroMemClass.coe_zero, ad_subalgebra_pow_coe]
  have had : LieAlgebra.ad R A (x : A) =
      LinearMap.mulLeft R (x : A) + -LinearMap.mulRight R (x : A) := by
    rw [← sub_eq_add_neg]
    exact LinearMap.ext fun _ ↦ rfl
  have hcomm : Commute (LinearMap.mulLeft R (x : A)) (-LinearMap.mulRight R (x : A)) := by
    refine Commute.neg_right (LinearMap.ext fun a ↦ ?_)
    simp [mul_assoc]
  have hpow : (LieAlgebra.ad R A (x : A)) ^ (2 * n) = 0 := by
    rw [had, hcomm.add_pow]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_le : k ≤ 2 * n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    by_cases hkn : n ≤ k
    · have hl : (LinearMap.mulLeft R (x : A)) ^ k = 0 := by
        refine LinearMap.ext fun a ↦ ?_
        rw [mulLeft_pow_apply, LinearMap.zero_apply, ← Nat.add_sub_of_le hkn, pow_add, hn,
          zero_mul, zero_mul]
      rw [hl, zero_mul, zero_mul]
    · have hr_le : n ≤ 2 * n - k := by omega
      have hr : (LinearMap.mulRight R (x : A)) ^ (2 * n - k) = 0 := by
        refine LinearMap.ext fun a ↦ ?_
        rw [mulRight_pow_apply, LinearMap.zero_apply, ← Nat.add_sub_of_le hr_le, pow_add, hn,
          zero_mul, mul_zero]
      rw [neg_pow, hr, mul_zero, mul_zero, zero_mul]
  rw [hpow, LinearMap.zero_apply]

/-- Taking `A = Module.End R M`, if `L` acts nilpotently on `M`, then the image Lie subalgebra
`L' = (LieModule.toEnd R L M).range` acts nilpotently on itself. -/
theorem actsNilpotently_range_toEnd_self (h : ActsNilpotently R L M) :
    ActsNilpotently R (LieModule.toEnd R L M).range (LieModule.toEnd R L M).range := by
  rw [actsNilpotently_iff]
  rintro ⟨f, x, rfl⟩
  exact is_nilpotent_ad_of_is_nilpotent (h x)

end PassingToImage

/-! ### Section 4.3: Lower central series induction and subalgebra enlargement -/

section KeyInductionLemma

variable {R : Type u₁} {L : Type u₂} {M : Type u₄}
variable [CommRing R] [LieRing L] [LieAlgebra R L]
variable [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

private lemma lie_top_eq_of_span_sup_eq_top {I : LieIdeal R L} {x : L}
    (hxI : (R ∙ x) ⊔ (I : Submodule R L) = ⊤) (N : LieSubmodule R L M) :
    (↑⁅(⊤ : LieIdeal R L), N⁆ : Submodule R M) =
      (N : Submodule R M).map (LieModule.toEnd R L M x) ⊔ (↑⁅I, N⁆ : Submodule R M) := by
  simp only [LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.sup_span, LieSubmodule.mem_top,
    true_and, Submodule.map_coe, LieModule.toEnd_apply_apply]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono fun z hz ↦ ?_)
  · rintro z ⟨y, n, hn : n ∈ N, rfl⟩
    have hy : y ∈ (R ∙ x) ⊔ (I : Submodule R L) := hxI.symm ▸ Submodule.mem_top
    rw [Submodule.mem_sup] at hy
    obtain ⟨u, hu, w, hw, rfl⟩ := hy
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hu
    simp only [SetLike.mem_coe, Submodule.span_union, Submodule.mem_sup]
    exact ⟨t • ⁅x, n⁆, Submodule.subset_span ⟨t • n, N.smul_mem' t hn, lie_smul t x n⟩,
      ⁅w, n⁆, Submodule.subset_span ⟨w, hw, n, hn, rfl⟩, by simp⟩
  · rcases hz with (⟨m, hm, rfl⟩ | ⟨y, -, m, hm, rfl⟩)
    exacts [⟨x, m, hm, rfl⟩, ⟨y, m, hm, rfl⟩]

/-- Key induction step for Engel's theorem: if `(R ∙ x) ⊔ I = ⊤` for a Lie ideal `I` of `L` and
`(LieModule.toEnd R L M x) ^ n = 0`, then `C_i M ≤ I.lcs M j` implies
`C_{i+n} M ≤ I.lcs M (j + 1)`. -/
theorem lcs_le_lcs_of_is_nilpotent_span_sup_eq_top {I : LieIdeal R L} {x : L}
    (hxI : (R ∙ x) ⊔ (I : Submodule R L) = ⊤) {n i j : ℕ}
    (hxn : (LieModule.toEnd R L M x) ^ n = 0)
    (hIM : LieModule.lowerCentralSeries R L M i ≤ I.lcs M j) :
    LieModule.lowerCentralSeries R L M (i + n) ≤ I.lcs M (j + 1) := by
  have hstep : ∀ l : ℕ,
      ((⊤ : LieIdeal R L).lcs M (i + l) : Submodule R M) ≤
        (I.lcs M j : Submodule R M).map ((LieModule.toEnd R L M x) ^ l) ⊔
          (I.lcs M (j + 1) : Submodule R M) := by
    intro l
    induction l with
    | zero =>
      simp only [add_zero, pow_zero, Module.End.one_eq_id, Submodule.map_id]
      exact le_sup_of_le_left hIM
    | succ l ih =>
      simp only [Nat.add_succ, LieIdeal.lcs_succ, lie_top_eq_of_span_sup_eq_top hxI, sup_le_iff]
      refine ⟨(Submodule.map_mono ih).trans ?_, le_sup_of_le_right ?_⟩
      · rw [Submodule.map_sup, ← Submodule.map_comp, ← Module.End.mul_eq_comp, ← pow_succ',
          ← I.lcs_succ]
        grw [LieSubmodule.coe_map_toEnd_le]
      · norm_cast
        gcongr
        exact le_trans (LieModule.antitone_lowerCentralSeries R L M le_self_add) hIM
  have hn := hstep n
  rw [hxn, Submodule.map_zero, bot_sup_eq] at hn
  exact hn

/-- If `(R ∙ x) ⊔ I = ⊤` for a Lie ideal `I` of `L`, `x` acts nilpotently on `M`, and `M` is
nilpotent as an `I`-module, then `M` is nilpotent as an `L`-module. -/
theorem isNilpotent_of_isNilpotent_span_sup_eq_top {I : LieIdeal R L} {x : L}
    (hxI : (R ∙ x) ⊔ (I : Submodule R L) = ⊤)
    (hnp : _root_.IsNilpotent (LieModule.toEnd R L M x))
    (hIM : LieModule.IsNilpotent I M) :
    LieModule.IsNilpotent L M := by
  obtain ⟨n, hn⟩ := hnp
  obtain ⟨k, hk⟩ := LieModule.IsNilpotent.nilpotent R I M
  have hk' : I.lcs M k = ⊥ := by
    simp only [← LieSubmodule.toSubmodule_inj, I.coe_lcs_eq, hk, LieSubmodule.bot_toSubmodule]
  have hmul : ∀ l : ℕ, LieModule.lowerCentralSeries R L M (l * n) ≤ I.lcs M l := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.succ_mul]
      exact lcs_le_lcs_of_is_nilpotent_span_sup_eq_top hxI hn ih
  rw [LieModule.isNilpotent_iff R]
  exact ⟨k * n, le_bot_iff.mp (hk' ▸ hmul k)⟩

end KeyInductionLemma

section MainArgument

attribute [local instance] LieSubalgebra.subsingleton_bot
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The set `s = {K : LieSubalgebra R L' | LieAlgebra.IsEngelian R K}` of Engelian Lie subalgebras
of `L'`. -/
def engelianSubalgebras (R : Type u₁) (L' : Type u₂) [CommRing R] [LieRing L']
    [LieAlgebra R L'] : Set (LieSubalgebra R L') :=
  {K : LieSubalgebra R L' | LieAlgebra.IsEngelian.{u₁, u₂, u₂} R K}

/-- Definitional unfolding of `engelianSubalgebras`. -/
theorem engelianSubalgebras_def (R : Type u₁) (L' : Type u₂) [CommRing R] [LieRing L']
    [LieAlgebra R L'] :
    engelianSubalgebras R L' =
      {K : LieSubalgebra R L' | LieAlgebra.IsEngelian.{u₁, u₂, u₂} R K} :=
  rfl

variable {R : Type u₁} {L' : Type u₂} [CommRing R] [LieRing L'] [LieAlgebra R L']

@[simp, grind =]
theorem mem_engelianSubalgebras_iff {K : LieSubalgebra R L'} :
    K ∈ engelianSubalgebras R L' ↔ LieAlgebra.IsEngelian.{u₁, u₂, u₂} R K :=
  Iff.rfl

/-- The trivial Lie subalgebra `⊥` belongs to `engelianSubalgebras R L'`. -/
theorem bot_mem_engelianSubalgebras :
    (⊥ : LieSubalgebra R L') ∈ engelianSubalgebras R L' := by
  intro M _i1 _i2 _i3 _i4 _h
  refine (isNilpotent_iff_exists_forall_iteratedLie_eq_zero (L := (⊥ : LieSubalgebra R L'))).mpr ?_
  refine ⟨1, fun x m ↦ ?_⟩
  rw [iteratedLie_succ, iteratedLie_zero, Subsingleton.elim (x 0) 0, zero_lie]

/-- The set `engelianSubalgebras R L'` of Engelian Lie subalgebras is nonempty. -/
theorem nonempty_engelianSubalgebras :
    (engelianSubalgebras R L').Nonempty :=
  ⟨⊥, bot_mem_engelianSubalgebras⟩

/-- If `L'` acts nilpotently on itself, then any Lie subalgebra `K ≤ L'` acts nilpotently on the
quotient `K`-module `L' ⧸ K.toLieSubmodule`. -/
theorem actsNilpotently_quotient_of_actsNilpotently_self (hL' : ActsNilpotently R L' L')
    (K : LieSubalgebra R L') :
    ActsNilpotently R K (L' ⧸ K.toLieSubmodule) := by
  intro x
  have hx : _root_.IsNilpotent (LieAlgebra.ad R L' x) := hL' x
  refine Module.End.IsNilpotent.mapQ ?_ hx
  intro y hy
  simp only [LieSubalgebra.coe_toLieSubmodule, LieSubalgebra.mem_toSubmodule] at hy
  simp only [LieSubalgebra.coe_toLieSubmodule, Submodule.mem_comap,
    LieSubalgebra.mem_toSubmodule]
  exact K.lie_mem x.2 hy

/-- If `L'` acts nilpotently on itself and `K ≤ L'` is an Engelian Lie subalgebra, then the
quotient `L' ⧸ K.toLieSubmodule` is a nilpotent Lie module over `K`. -/
theorem isNilpotent_quotient_of_isEngelian (hL' : ActsNilpotently R L' L')
    {K : LieSubalgebra R L'} (hK : LieAlgebra.IsEngelian.{u₁, u₂, u₂} R K) :
    LieModule.IsNilpotent K (L' ⧸ K.toLieSubmodule) :=
  hK (L' ⧸ K.toLieSubmodule) (actsNilpotently_quotient_of_actsNilpotently_self hL' K)

/-- If `L'` acts nilpotently on itself and `K` is a proper Engelian Lie subalgebra (`K ≠ ⊤`), then
`K` is strictly contained in its normalizer `K.normalizer`. -/
theorem lt_normalizer_of_isEngelian_ne_top (hL' : ActsNilpotently R L' L')
    {K : LieSubalgebra R L'} (hK : LieAlgebra.IsEngelian.{u₁, u₂, u₂} R K) (hK_ne : K ≠ ⊤) :
    K < K.normalizer := by
  apply lt_of_le_of_ne K.le_normalizer
  rw [Ne, eq_comm, K.normalizer_eq_self_iff, ← Ne, ← LieSubmodule.nontrivial_iff_ne_bot R K]
  have : Nontrivial (L' ⧸ K.toLieSubmodule) := Submodule.Quotient.nontrivial_iff.2 <| by simpa
  have : LieModule.IsNilpotent K (L' ⧸ K.toLieSubmodule) :=
    isNilpotent_quotient_of_isEngelian hL' hK
  exact nontrivial_max_triv_of_is_nilpotent (R := R) (L := K) (M := L' ⧸ K.toLieSubmodule)

/-- If `L'` acts nilpotently on itself and `K` is a proper Engelian Lie subalgebra (`K ≠ ⊤`),
then there exists `x ∈ L' \ K` such that `⁅k, x⁆ ∈ K` for all `k ∈ K`. -/
theorem exists_notMem_and_lie_mem_of_isEngelian_ne_top (hL' : ActsNilpotently R L' L')
    {K : LieSubalgebra R L'} (hK : LieAlgebra.IsEngelian.{u₁, u₂, u₂} R K) (hK_ne : K ≠ ⊤) :
    ∃ x : L', x ∉ K ∧ ∀ k ∈ K, ⁅k, x⁆ ∈ K := by
  obtain ⟨x, hx₁, hx₂⟩ :=
    IsConcreteLE.exists_of_lt (lt_normalizer_of_isEngelian_ne_top hL' hK hK_ne)
  exact ⟨x, hx₂, (K.mem_normalizer_iff' x).mp hx₁⟩

/-- Given a Lie subalgebra `K` of `L'` and an element `x ∈ K.normalizer`, this is the enlarged Lie
subalgebra `K' = (R ∙ x) ⊔ K`. -/
def adjoinNormalizerSubalgebra (K : LieSubalgebra R L') (x : L')
    (hx : x ∈ K.normalizer) : LieSubalgebra R L' :=
  { (R ∙ x) ⊔ (K : Submodule R L') with
    lie_mem' := fun {_ _} ↦ LieSubalgebra.lie_mem_sup_of_mem_normalizer hx }

/-- The underlying `R`-submodule of `adjoinNormalizerSubalgebra K x hx` is `(R ∙ x) ⊔ K`. -/
@[simp, grind =]
theorem coe_adjoinNormalizerSubalgebra (K : LieSubalgebra R L') (x : L')
    (hx : x ∈ K.normalizer) :
    (adjoinNormalizerSubalgebra K x hx : Submodule R L') = (R ∙ x) ⊔ (K : Submodule R L') :=
  rfl

/-- An element `y : L'` belongs to `adjoinNormalizerSubalgebra K x hx` if and only if
`y = t • x + k` for some `t : R` and `k ∈ K`. -/
theorem mem_adjoinNormalizerSubalgebra_iff {K : LieSubalgebra R L'} {x : L'}
    (hx : x ∈ K.normalizer) {y : L'} :
    y ∈ adjoinNormalizerSubalgebra K x hx ↔ ∃ (t : R) (k : L'), k ∈ K ∧ y = t • x + k := by
  change y ∈ (R ∙ x) ⊔ (K : Submodule R L') ↔ _
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨u, hu, k, hk, rfl⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hu
    exact ⟨t, k, hk, rfl⟩
  · rintro ⟨t, k, hk, rfl⟩
    exact ⟨t • x, Submodule.mem_span_singleton.mpr ⟨t, rfl⟩, k, hk, rfl⟩

/-- The original Lie subalgebra `K` is contained in `adjoinNormalizerSubalgebra K x hx`. -/
theorem le_adjoinNormalizerSubalgebra (K : LieSubalgebra R L') (x : L')
    (hx : x ∈ K.normalizer) :
    K ≤ adjoinNormalizerSubalgebra K x hx :=
  (LieSubalgebra.toSubmodule_le_toSubmodule K (adjoinNormalizerSubalgebra K x hx)).mp le_sup_right

/-- The normalizer element `x` belongs to `adjoinNormalizerSubalgebra K x hx`. -/
theorem self_mem_adjoinNormalizerSubalgebra (K : LieSubalgebra R L') (x : L')
    (hx : x ∈ K.normalizer) :
    x ∈ adjoinNormalizerSubalgebra K x hx :=
  Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton x))

/-- When `x ∈ K.normalizer` and `x ∉ K`, the enlarged Lie subalgebra
`adjoinNormalizerSubalgebra K x hx` strictly contains `K`. -/
theorem lt_adjoinNormalizerSubalgebra {K : LieSubalgebra R L'} {x : L'}
    (hx : x ∈ K.normalizer) (hxK : x ∉ K) :
    K < adjoinNormalizerSubalgebra K x hx :=
  lt_iff_le_and_ne.mpr
    ⟨le_adjoinNormalizerSubalgebra K x hx,
      fun h ↦ hxK (h.symm ▸ self_mem_adjoinNormalizerSubalgebra K x hx)⟩

/-- The enlarged Lie subalgebra `adjoinNormalizerSubalgebra K x hx` is contained in
`K.normalizer`. -/
theorem adjoinNormalizerSubalgebra_le_normalizer {K : LieSubalgebra R L'} {x : L'}
    (hx : x ∈ K.normalizer) :
    adjoinNormalizerSubalgebra K x hx ≤ K.normalizer := by
  rw [← LieSubalgebra.toSubmodule_le_toSubmodule]
  exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hx) K.le_normalizer

/-- The subalgebra `K` embeds as a Lie ideal inside `adjoinNormalizerSubalgebra K x hx`. -/
theorem exists_ideal_adjoinNormalizerSubalgebra (K : LieSubalgebra R L') (x : L')
    (hx : x ∈ K.normalizer) :
    ∃ I : LieIdeal R (adjoinNormalizerSubalgebra K x hx),
      (I : LieSubalgebra R (adjoinNormalizerSubalgebra K x hx)) =
        LieSubalgebra.ofLe (le_adjoinNormalizerSubalgebra K x hx) :=
  LieSubalgebra.exists_nested_lieIdeal_ofLe_normalizer
    (le_adjoinNormalizerSubalgebra K x hx) (adjoinNormalizerSubalgebra_le_normalizer hx)

/-- If `K` is an Engelian Lie subalgebra of `L'` and `x ∈ K.normalizer`, then the enlarged Lie
subalgebra `adjoinNormalizerSubalgebra K x hx` is also Engelian. -/
theorem isEngelian_adjoinNormalizerSubalgebra {K : LieSubalgebra R L'} {x : L'}
    (hx : x ∈ K.normalizer) (hK : LieAlgebra.IsEngelian.{u₁, u₂, u₄} R K) :
    LieAlgebra.IsEngelian.{u₁, u₂, u₄} R (adjoinNormalizerSubalgebra K x hx) := by
  let K' := adjoinNormalizerSubalgebra K x hx
  have hxK' : x ∈ K' := self_mem_adjoinNormalizerSubalgebra K x hx
  have hKK' : K ≤ K' := le_adjoinNormalizerSubalgebra K x hx
  intro M _i1 _i2 _i3 _i4 h
  obtain ⟨I, hI₁ : (I : LieSubalgebra R K') = LieSubalgebra.ofLe hKK'⟩ :=
    exists_ideal_adjoinNormalizerSubalgebra K x hx
  have hI₂ : R ∙ (⟨x, hxK'⟩ : K') ⊔ LieSubmodule.toSubmodule I = ⊤ := by
    rw [← LieIdeal.toLieSubalgebra_toSubmodule R K' I, hI₁]
    apply Submodule.map_injective_of_injective (K' : Submodule R L').injective_subtype
    simp only [LieSubalgebra.coe_ofLe, Submodule.map_sup, Submodule.map_subtype_range_inclusion,
      Submodule.map_top, Submodule.range_subtype]
    rw [Submodule.map_subtype_span_singleton]
    rfl
  have e : K ≃ₗ⁅R⁆ I :=
    (LieSubalgebra.equivOfLe hKK').trans
      (LieEquiv.ofEq _ _ ((LieSubalgebra.coe_set_eq _ _).mpr hI₁.symm))
  have hI₃ : LieAlgebra.IsEngelian.{u₁, u₂, u₄} R I := e.isEngelian_iff.mp hK
  exact isNilpotent_of_isNilpotent_span_sup_eq_top hI₂ (h _) (hI₃ _ fun y ↦ h y)

/-- Key subalgebra enlargement claim in the proof of Engel's theorem: if `L'` acts nilpotently on
itself, then every proper Engelian Lie subalgebra `K ∈ engelianSubalgebras R L'` (`K ≠ ⊤`) is
strictly contained in some `K' ∈ engelianSubalgebras R L'`. -/
theorem exists_gt_mem_engelianSubalgebras (hL' : ActsNilpotently R L' L')
    {K : LieSubalgebra R L'} (hKs : K ∈ engelianSubalgebras R L') (hK_ne : K ≠ ⊤) :
    ∃ K' ∈ engelianSubalgebras R L', K < K' := by
  obtain ⟨x, hx₁, hx₂⟩ :=
    IsConcreteLE.exists_of_lt (lt_normalizer_of_isEngelian_ne_top hL' hKs hK_ne)
  exact ⟨adjoinNormalizerSubalgebra K x hx₁,
    isEngelian_adjoinNormalizerSubalgebra hx₁ hKs,
    lt_adjoinNormalizerSubalgebra hx₁ hx₂⟩

end MainArgument

/-! ### Section 6: Weaker subalgebra lattice maximality condition -/

section SubalgebraMaximality

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The subalgebra lattice maximality property: every nonempty set `s` of Lie subalgebras of `L`
contains a maximal element `K ∈ s`. -/
def HasSubalgebraMaximalElement (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] : Prop :=
  ∀ s : Set (LieSubalgebra R L), s.Nonempty → ∃ K ∈ s, ∀ K' ∈ s, K ≤ K' → K = K'

/-- Definitional unfolding of `HasSubalgebraMaximalElement`. -/
theorem hasSubalgebraMaximalElement_def (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    HasSubalgebraMaximalElement R L =
      ∀ s : Set (LieSubalgebra R L), s.Nonempty → ∃ K ∈ s, ∀ K' ∈ s, K ≤ K' → K = K' :=
  rfl

variable {R : Type u₁} {L : Type u₂} {L₂ : Type u₃} {M : Type u₄}
variable [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing L₂] [LieAlgebra R L₂]
variable [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

@[simp, grind =]
theorem hasSubalgebraMaximalElement_iff :
    HasSubalgebraMaximalElement R L ↔
      ∀ s : Set (LieSubalgebra R L), s.Nonempty → ∃ K ∈ s, ∀ K' ∈ s, K ≤ K' → K = K' :=
  Iff.rfl

/-- The subalgebra lattice maximality condition `HasSubalgebraMaximalElement R L` holds if and only
if the strict containment relation `>` is well-founded on `LieSubalgebra R L`. -/
theorem hasSubalgebraMaximalElement_iff_wellFoundedGT :
    HasSubalgebraMaximalElement R L ↔ WellFoundedGT (LieSubalgebra R L) := by
  have hlt (K K' : LieSubalgebra R L) : (K ≤ K' → K = K') ↔ ¬ K < K' := by
    rw [lt_iff_le_and_ne, not_and]
    exact ⟨fun h hle hne ↦ hne (h hle), fun h hle ↦ by_contra (h hle)⟩
  simp only [hasSubalgebraMaximalElement_iff, WellFounded.wellFounded_iff_has_min]
  refine forall₂_congr fun s _ ↦ exists_congr fun K ↦ and_congr_right fun _ ↦
    forall₂_congr fun K' _ ↦ hlt K K'

/-- Every Noetherian Lie algebra satisfies the subalgebra lattice maximality property
`HasSubalgebraMaximalElement R L`. -/
theorem hasSubalgebraMaximalElement_of_isNoetherian [IsNoetherian R L] :
    HasSubalgebraMaximalElement R L :=
  hasSubalgebraMaximalElement_iff_wellFoundedGT.mpr
    (LieSubalgebra.wellFoundedGT_of_noetherian R L)

/-- The subalgebra lattice maximality condition `HasSubalgebraMaximalElement` passes to surjective
homomorphic images of Lie algebras. -/
theorem hasSubalgebraMaximalElement_of_surjective {f : L →ₗ⁅R⁆ L₂}
    (hf : Function.Surjective f) (hL : HasSubalgebraMaximalElement R L) :
    HasSubalgebraMaximalElement R L₂ := by
  have hcomap_le : ∀ {K₁ K₂ : LieSubalgebra R L₂}, K₁.comap f ≤ K₂.comap f ↔ K₁ ≤ K₂ := by
    intro K₁ K₂
    refine ⟨fun h y hy ↦ ?_, fun h x hx ↦ h hx⟩
    obtain ⟨x, rfl⟩ := hf y
    exact h hy
  intro s hs
  obtain ⟨_, ⟨K, hKs, rfl⟩, hKmax⟩ :=
    hL ((fun K : LieSubalgebra R L₂ ↦ K.comap f) '' s) (hs.image _)
  refine ⟨K, hKs, fun K' hK's hKK' ↦ ?_⟩
  have hEq : K.comap f = K'.comap f :=
    hKmax (K'.comap f) ⟨K', hK's, rfl⟩ (hcomap_le.mpr hKK')
  exact le_antisymm hKK' (hcomap_le.mp hEq.ge)

/-- Subalgebra-enlargement criterion: if the image subalgebra `L' = (LieModule.toEnd R L M).range`
satisfies the subalgebra lattice maximality condition, then `M` is nilpotent if and only if `L`
acts nilpotently on `M`. -/
theorem isNilpotent_iff_forall_of_range_hasSubalgebraMaximalElement
    (hL' : HasSubalgebraMaximalElement R (LieModule.toEnd R L M).range) :
    LieModule.IsNilpotent L M ↔ ∀ x : L, _root_.IsNilpotent (LieModule.toEnd R L M x) := by
  refine ⟨fun _ ↦ actsNilpotently_of_isNilpotent (R := R) (L := L) (M := M), fun h ↦ ?_⟩
  rw [← is_nilpotent_range_to_endomorphism_iff (R := R)]
  let L' := (LieModule.toEnd R L M).range
  have hL'_act : ActsNilpotently R L' L' := actsNilpotently_range_toEnd_self h
  obtain ⟨K, hKs, hKmax⟩ := hL' (engelianSubalgebras R L') nonempty_engelianSubalgebras
  have hK_top : K = ⊤ := by
    by_contra hK_ne
    obtain ⟨K', hK's, hKK'⟩ := exists_gt_mem_engelianSubalgebras hL'_act hKs hK_ne
    exact hKK'.ne (hKmax K' hK's hKK'.le)
  rw [hK_top, mem_engelianSubalgebras_iff] at hKs
  rw [← LieModule.isNilpotent_of_top_iff (R := R)]
  refine hKs M fun x ↦ ?_
  obtain ⟨y, hy⟩ := x.1.2
  simpa [LieSubalgebra.toEnd_eq, ← hy] using h y

/-- Any Lie algebra `L` whose lattice of Lie subalgebras satisfies the maximality condition
`HasSubalgebraMaximalElement R L` is Engelian. -/
theorem isEngelian_of_hasSubalgebraMaximalElement
    (hL : HasSubalgebraMaximalElement R L) :
    LieAlgebra.IsEngelian.{u₁, u₂, u₄} R L := by
  intro M _i1 _i2 _i3 _i4 h
  have hL' : HasSubalgebraMaximalElement R (LieModule.toEnd R L M).range :=
    hasSubalgebraMaximalElement_of_surjective (LieModule.toEnd R L M).surjective_rangeRestrict hL
  exact (isNilpotent_iff_forall_of_range_hasSubalgebraMaximalElement hL').mpr h

/-- If `L` satisfies `HasSubalgebraMaximalElement R L`, then a Lie module `M` over `L` is nilpotent
if and only if `L` acts nilpotently on `M`. -/
theorem isNilpotent_iff_forall_of_hasSubalgebraMaximalElement
    (hL : HasSubalgebraMaximalElement R L) :
    LieModule.IsNilpotent L M ↔ ∀ x : L, _root_.IsNilpotent (LieModule.toEnd R L M x) :=
  ⟨fun _ ↦ actsNilpotently_of_isNilpotent (R := R) (L := L) (M := M),
    fun h ↦ isEngelian_of_hasSubalgebraMaximalElement hL M h⟩

end SubalgebraMaximality

/-! ### Section 4: Engel's theorem and Section 3.2 uniform-exponent corollary -/

section EngelsTheorem

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type u₁} {L : Type u₂} {M : Type u₄}
variable [CommRing R] [LieRing L] [LieAlgebra R L]
variable [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- Every Noetherian Lie algebra is Engelian. -/
theorem is_engelian_of_is_noetherian [IsNoetherian R L] :
    LieAlgebra.IsEngelian.{u₁, u₂, u₄} R L :=
  isEngelian_of_hasSubalgebraMaximalElement hasSubalgebraMaximalElement_of_isNoetherian

/-- Engel's theorem: a Lie module `M` over a Noetherian Lie algebra `L` is nilpotent if and only if
every `x : L` acts as a nilpotent endomorphism `LieModule.toEnd R L M x`. -/
theorem is_nilpotent_iff_forall [IsNoetherian R L] :
    LieModule.IsNilpotent L M ↔ ∀ x : L, _root_.IsNilpotent (LieModule.toEnd R L M x) :=
  ⟨fun _ ↦ actsNilpotently_of_isNilpotent (R := R) (L := L) (M := M),
    fun h ↦ is_engelian_of_is_noetherian M h⟩

/-- Engel's theorem restated in terms of `ActsNilpotently`: a Lie module `M` over a Noetherian Lie
algebra `L` is nilpotent if and only if `L` acts nilpotently on `M`. -/
theorem isNilpotent_iff_actsNilpotently [IsNoetherian R L] :
    LieModule.IsNilpotent L M ↔ ActsNilpotently R L M :=
  is_nilpotent_iff_forall

/-- Module-Noetherian variant of Engel's theorem: if `M` is Noetherian as an `R`-module, then `M`
is nilpotent over `L` if and only if every `x : L` acts nilpotently on `M`. -/
theorem isNilpotent_iff_forall_of_isNoetherian_module [IsNoetherian R M] :
    LieModule.IsNilpotent L M ↔ ∀ x : L, _root_.IsNilpotent (LieModule.toEnd R L M x) := by
  have hL' : HasSubalgebraMaximalElement R (LieModule.toEnd R L M).range :=
    hasSubalgebraMaximalElement_of_isNoetherian
  exact isNilpotent_iff_forall_of_range_hasSubalgebraMaximalElement hL'

/-- Uniform-exponent corollary of Engel's theorem: when `L` is Noetherian as an `R`-module,
pointwise nilpotency `∀ x, ∃ k, φ_x^k = 0` is equivalent to uniform nilpotency
`∃ k, ∀ x, φ_x^k = 0`. -/
theorem forall_exists_pow_toEnd_eq_zero_iff_exists_forall [IsNoetherian R L] :
    (∀ x : L, ∃ k : ℕ, (LieModule.toEnd R L M x) ^ k = 0) ↔
      (∃ k : ℕ, ∀ x : L, (LieModule.toEnd R L M x) ^ k = 0) := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ x ↦ ⟨k, hk x⟩⟩
  have : LieModule.IsNilpotent L M := (is_nilpotent_iff_forall (R := R)).mpr h
  exact nilpotent_endo_of_nilpotent_module

end EngelsTheorem

/-! ### Section 4: Traditional versions of Engel's theorem -/

section TraditionalEngel

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A Noetherian Lie algebra `L` over a commutative ring `R` is nilpotent if and only if it acts
nilpotently on itself. -/
theorem isNilpotent_lieAlgebra_iff_actsNilpotently {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] [IsNoetherian R L] :
    LieRing.IsNilpotent L ↔ ActsNilpotently R L L :=
  isNilpotent_iff_actsNilpotently

/-- Traditional Engel's theorem, part (a): a finite-dimensional Lie algebra `L` over a field `K` is
nilpotent if and only if it acts nilpotently on itself. -/
theorem engel_traditional_part_a {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] :
    LieRing.IsNilpotent L ↔ ActsNilpotently K L L :=
  isNilpotent_lieAlgebra_iff_actsNilpotently

/-- Traditional Engel's theorem, part (a), stated in terms of the adjoint action
`LieAlgebra.ad K L`. -/
theorem engel_traditional_part_a_ad {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] :
    LieRing.IsNilpotent L ↔ ∀ x : L, _root_.IsNilpotent (LieAlgebra.ad K L x) :=
  is_nilpotent_iff_forall

/-- Commutative-ring generalization of traditional Engel's theorem, part (b): if `M` is a
nontrivial `R`-module and `L ⊆ Module.End R M` is a Noetherian Lie subalgebra consisting of
nilpotent endomorphisms, then there exists a nonzero element `m₀ : M` such that `⁅x, m₀⁆ = 0` for
all `x : L`. -/
theorem engel_traditional_part_b_noetherian {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Nontrivial M] (L : LieSubalgebra R (Module.End R M)) [IsNoetherian R L]
    (hL : ∀ x ∈ L, _root_.IsNilpotent x) :
    ∃ m₀ : M, m₀ ≠ 0 ∧ ∀ x : L, ⁅x, m₀⁆ = 0 := by
  have : LieModule.IsNilpotent L M := by
    rw [is_nilpotent_iff_forall (R := R)]
    intro x
    simpa [LieSubalgebra.toEnd_eq] using hL x.1 x.2
  exact exists_ne_zero_forall_lie_eq_zero

/-- Traditional Engel's theorem, part (b): if `M` is a nontrivial finite-dimensional vector space
over a field `K` and `L ⊆ Module.End K M` is a Lie subalgebra consisting of nilpotent
endomorphisms, then there exists a nonzero element `m₀ : M` such that `⁅x, m₀⁆ = 0` for all
`x : L`. -/
theorem engel_traditional_part_b {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [Nontrivial M] [FiniteDimensional K M] (L : LieSubalgebra K (Module.End K M))
    (hL : ∀ x ∈ L, _root_.IsNilpotent x) :
    ∃ m₀ : M, m₀ ≠ 0 ∧ ∀ x : L, ⁅x, m₀⁆ = 0 :=
  engel_traditional_part_b_noetherian L hL

/-- Traditional Engel's theorem, part (b), stated directly in terms of endomorphism application
`x m₀ = 0` for all `x ∈ L`. -/
theorem engel_traditional_part_b_apply {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [Nontrivial M] [FiniteDimensional K M] (L : LieSubalgebra K (Module.End K M))
    (hL : ∀ x ∈ L, _root_.IsNilpotent x) :
    ∃ m₀ : M, m₀ ≠ 0 ∧ ∀ x ∈ L, x m₀ = 0 := by
  obtain ⟨m₀, hm₀, hkill⟩ := engel_traditional_part_b L hL
  exact ⟨m₀, hm₀, fun x hx ↦ hkill ⟨x, hx⟩⟩

end TraditionalEngel

end Papers.arxiv_2304_10424
