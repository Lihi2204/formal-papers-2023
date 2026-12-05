module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. K. Bhuniya, Puja Sarkar, "On the
   Jacobson radical and semisimplicity of a semiring", arXiv:2306.16417,
   https://arxiv.org/abs/2306.16417. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Basic
public import Papers.arxiv_2306_16417.Defs

/-!
# Minimal and Simple Semimodules and Hoehnke Properties of the Jacobson Radicals

This module formalizes Sections 2 and 3 (through Example 3.4) of A. K. Bhuniya and Puja Sarkar,
"On the Jacobson radical and semisimplicity of a semiring" (`arXiv:2306.16417`), proved entirely
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- **Cyclic generation of minimal semimodules** (`isMinimalSemimodule_iff_cyclic`,
  `isMinimalSemimodule_iff_forall_rsmul`, `main.tex` Lemma 2.2): a nonzero right `S`-semimodule
  `M` is minimal if and only if `m · S = M` for every nonzero `m ∈ M`.
- **Coincidence of minimal and simple semimodules over rings** (`nonUnitalRing_minimal_add_inv`,
  `nonUnitalRing_isMinimal_iff_isSimple`, `main.tex` Section 2): over a non-unital ring `R`,
  every minimal right `R`-semimodule is an abelian group, so minimal and simple right
  `R`-semimodules coincide.
- **Saturation of right ideals** (`rightIdeal_isSaturated_iff_iUnion`,
  `rightIdeal_saturation_eq_self_iff`, `main.tex` Section 2): characterization of `μ`-saturated
  and Bourne-saturated (`Ī = I`) right ideals in terms of congruence classes.
- **Change of scalars along quotient congruences** (`ringConMkHom`, `pullbackRightSemimodule`,
  `ringCon_le_ann_of_quotient`, `quotient_isMinimal_iff_comap`, `quotient_isSimple_iff_comap`,
  `RightSemimodule.descend`, `ann_quotient_iff`, `subsemimodule_quotient_equiv`,
  `semimoduleCon_quotient_equiv`, `isMinimal_quotient_iff`, `isSimple_quotient_iff`,
  `main.tex` Lemma 2.3).
- **Coincidence with the classical Jacobson radical for rings** (`ringJacobsonIdeal`,
  `nonUnitalRing_radM_eq_radS`, `nonUnitalRing_radS_eq_bourneRingCon`,
  `nonUnitalRing_zero_class_radS`, `main.tex` Example 3.2).
- **Hoehnke radical property** (`surjective_map_radM_le`, `surjective_map_radS_le`,
  `radM_quotient_radM`, `radS_quotient_radS`, `main.tex` Theorem 3.3).
- **Boolean group semirings (Example 3.4)** (`augHom`, `trivialBooleanSemimodule`,
  `trivialBooleanSemimodule_isSimple`, `booleanGroupSemiring_minimal_equiv_trivial`,
  `booleanGroupSemiring_minimal_iff_simple`, `booleanGroupSemiring_radM_eq_ker_aug`,
  `booleanGroupSemiring_radS_eq_ker_aug`, `booleanGroupSemiring_unit_counterexample`,
  `booleanGroupSemiring_radM_ne_top`): for a finite group `G`, every minimal `𝔹[G]`-semimodule is
  isomorphic to the trivial `𝔹[G]`-semimodule `𝔹` acted on via the augmentation homomorphism
  `ε : 𝔹[G] →+* 𝔹`, so `rad_m(𝔹[G]) = rad_s(𝔹[G]) = ker ε ≠ ⊤` (refuting the claim in
  `main.tex` Example 3.4 that `rad_m(𝔹[G]) = ∇_{𝔹[G]}`).
-/

namespace Papers.arxiv_2306_16417

universe u v w

public section

/-! ### Minimal semimodules and cyclic generation -/

section MinimalSemimodules

variable {S : Type u} {M : Type v} [NonUnitalSemiring S] [AddCommMonoid M] [RightSemimodule S M]

/-- A nontrivial right `S`-semimodule `M` is minimal if and only if every nonzero element `m ∈ M`
generates `M` cyclically. -/
theorem isMinimalSemimodule_iff_cyclic [Nontrivial M] :
    IsMinimalSemimodule S M ↔ ∀ m : M, m ≠ 0 → RightSubsemimodule.cyclic (S := S) m = ⊤ := by
  rw [isMinimalSemimodule_def]
  constructor
  · rintro ⟨⟨m₀, s₀, hm₀s₀⟩, hsub⟩ m hm
    let rightAnn : RightSubsemimodule S M :=
      { carrier := {x : M | ∀ s : S, rsmul x s = 0}
        zero_mem' := fun s ↦ zero_rsmul s
        add_mem' := fun {m₁ m₂} h₁ h₂ s ↦ by rw [add_rsmul, h₁ s, h₂ s, add_zero]
        rsmul_mem' := fun {x} t hx s ↦ by rw [← rsmul_mul, hx (t * s)] }
    have hann_eq : rightAnn = ⊥ := by
      rcases hsub rightAnn with hbot | htop
      · exact hbot
      · exfalso
        have hm₀ : m₀ ∈ rightAnn := htop ▸ RightSubsemimodule.mem_top m₀
        exact hm₀s₀ (hm₀ s₀)
    have hm_not_ann : m ∉ rightAnn := by
      rw [hann_eq, RightSubsemimodule.mem_bot]
      exact hm
    have hex : ∃ s : S, rsmul m s ≠ 0 := by
      by_contra h
      push Not at h
      exact hm_not_ann h
    rcases hex with ⟨s, hs⟩
    rcases hsub (RightSubsemimodule.cyclic (S := S) m) with hbot | htop
    · exfalso
      have hmem : rsmul m s ∈ RightSubsemimodule.cyclic (S := S) m :=
        (RightSubsemimodule.mem_cyclic_iff m (rsmul m s)).mpr ⟨s, rfl⟩
      rw [hbot, RightSubsemimodule.mem_bot] at hmem
      exact hs hmem
    · exact htop
  · intro hcyc
    refine ⟨?_, ?_⟩
    · obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
      have hmem : m₀ ∈ RightSubsemimodule.cyclic (S := S) m₀ :=
        hcyc m₀ hm₀ ▸ RightSubsemimodule.mem_top m₀
      rcases (RightSubsemimodule.mem_cyclic_iff m₀ m₀).mp hmem with ⟨s₀, hs₀⟩
      exact ⟨m₀, s₀, hs₀.symm ▸ hm₀⟩
    · intro N
      by_cases hN : N = ⊥
      · exact Or.inl hN
      · right
        have hex : ∃ m : M, m ≠ 0 ∧ m ∈ N := by
          by_contra hall
          push Not at hall
          apply hN
          ext x
          rw [RightSubsemimodule.mem_bot]
          refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ N.zero_mem⟩
          by_contra hx0
          exact hall x hx0 hx
        rcases hex with ⟨m, hm0, hmN⟩
        ext x
        simp only [RightSubsemimodule.mem_top, iff_true]
        have hx : x ∈ RightSubsemimodule.cyclic (S := S) m :=
          hcyc m hm0 ▸ RightSubsemimodule.mem_top x
        rcases (RightSubsemimodule.mem_cyclic_iff m x).mp hx with ⟨s, rfl⟩
        exact N.rsmul_mem s hmN

/-- A right `S`-semimodule `M` is minimal if and only if `M` has a nonzero element and for every
nonzero `m ∈ M` and every `n ∈ M`, there exists `s ∈ S` with `rsmul m s = n`. -/
theorem isMinimalSemimodule_iff_forall_rsmul :
    IsMinimalSemimodule S M ↔
      (∃ m : M, m ≠ 0) ∧ ∀ m : M, m ≠ 0 → ∀ n : M, ∃ s : S, rsmul m s = n := by
  constructor
  · intro hM
    rcases (isMinimalSemimodule_def S M).mp hM with ⟨⟨m₀, s₀, hm₀s₀⟩, _⟩
    have hm₀ : m₀ ≠ 0 := fun h ↦ hm₀s₀ (by rw [h, zero_rsmul])
    have : Nontrivial M := ⟨⟨m₀, 0, hm₀⟩⟩
    refine ⟨⟨m₀, hm₀⟩, fun m hm n ↦ ?_⟩
    have hmem : n ∈ RightSubsemimodule.cyclic (S := S) m :=
      (isMinimalSemimodule_iff_cyclic.mp hM m hm) ▸ RightSubsemimodule.mem_top n
    exact (RightSubsemimodule.mem_cyclic_iff m n).mp hmem
  · rintro ⟨⟨m₀, hm₀⟩, hgen⟩
    have : Nontrivial M := ⟨⟨m₀, 0, hm₀⟩⟩
    apply isMinimalSemimodule_iff_cyclic.mpr
    intro m hm
    ext n
    simp only [RightSubsemimodule.mem_top, RightSubsemimodule.mem_cyclic_iff, iff_true]
    exact hgen m hm n

end MinimalSemimodules

/-! ### Minimal and simple semimodules over non-unital rings -/

section NonUnitalRingSemimodules

variable {R : Type u} {M : Type v} [NonUnitalRing R] [AddCommMonoid M] [RightSemimodule R M]

/-- Every element of a minimal right semimodule over a non-unital ring admits an additive
inverse. -/
theorem nonUnitalRing_minimal_add_inv (hM : IsMinimalSemimodule R M) (m : M) :
    ∃ m' : M, m + m' = 0 := by
  by_cases hm : m = 0
  · exact ⟨0, by rw [hm, add_zero]⟩
  · rcases (isMinimalSemimodule_iff_forall_rsmul.mp hM).2 m hm m with ⟨s, hs⟩
    refine ⟨rsmul m (-s), ?_⟩
    calc
      m + rsmul m (-s) = rsmul m s + rsmul m (-s) := by rw [hs]
      _ = rsmul m (s + -s) := (rsmul_add m s (-s)).symm
      _ = rsmul m (0 : R) := by rw [add_neg_cancel]
      _ = 0 := rsmul_zero m

private def zeroClassSubsemimodule (θ : RightSemimoduleCon R M) : RightSubsemimodule R M where
  carrier := {m : M | θ m 0}
  zero_mem' := θ.refl 0
  add_mem' {m₁ m₂} h₁ h₂ := by simpa using θ.add h₁ h₂
  rsmul_mem' {m} r hm := by simpa [zero_rsmul] using θ.rsmul_compat r hm

/-- Over a non-unital ring, a right semimodule is minimal if and only if it is simple. -/
theorem nonUnitalRing_isMinimal_iff_isSimple :
    IsMinimalSemimodule R M ↔ IsSimpleSemimodule R M := by
  refine ⟨fun hM ↦ (isSimpleSemimodule_def R M).mpr ⟨hM, fun θ ↦ ?_⟩,
    IsSimpleSemimodule.isMinimal⟩
  rcases (isMinimalSemimodule_def R M).mp hM with ⟨_, hsub⟩
  rcases hsub (zeroClassSubsemimodule θ) with hbot | htop
  · left
    ext m₁ m₂
    rw [RightSemimoduleCon.bot_apply]
    refine ⟨fun h12 ↦ ?_, fun h12 ↦ h12 ▸ θ.refl m₁⟩
    rcases nonUnitalRing_minimal_add_inv hM m₂ with ⟨m₂', hm₂'⟩
    have hmem : m₁ + m₂' ∈ zeroClassSubsemimodule θ := by
      change θ (m₁ + m₂') 0
      rw [← hm₂']
      exact θ.add h12 (θ.refl m₂')
    rw [hbot, RightSubsemimodule.mem_bot] at hmem
    calc
      m₁ = m₁ + (m₂ + m₂') := by rw [hm₂', add_zero]
      _ = (m₁ + m₂') + m₂ := by rw [← add_assoc, add_right_comm]
      _ = m₂ := by rw [hmem, zero_add]
  · right
    ext m₁ m₂
    refine ⟨fun _ ↦ RightSemimoduleCon.top_apply m₁ m₂, fun _ ↦ ?_⟩
    have hm₁ : θ m₁ 0 := by
      change m₁ ∈ zeroClassSubsemimodule θ
      rw [htop]
      exact RightSubsemimodule.mem_top m₁
    have hm₂ : θ m₂ 0 := by
      change m₂ ∈ zeroClassSubsemimodule θ
      rw [htop]
      exact RightSubsemimodule.mem_top m₂
    exact θ.trans hm₁ (θ.symm hm₂)

end NonUnitalRingSemimodules

/-! ### Saturated and Bourne-saturated right ideals -/

section IdealSaturation

variable {S : Type u} [NonUnitalSemiring S]

/-- A right ideal `I` is `μ`-saturated if and only if `I` equals the union of the `μ`-classes of
its elements. -/
theorem rightIdeal_isSaturated_iff_iUnion (I : RightIdeal S) (μ : RightCon S) :
    I.IsSaturated μ ↔ (I : Set S) = ⋃ a ∈ (I : Set S), μ.equivClass a := by
  rw [I.isSaturated_def]
  constructor
  · intro hsat
    ext x
    simp only [SetLike.mem_coe, Set.mem_iUnion, μ.mem_equivClass_iff]
    exact ⟨fun hx ↦ ⟨x, hx, μ.refl x⟩, fun ⟨a, ha, hxa⟩ ↦ hsat hxa ha⟩
  · intro heq s i hsi hi
    have hs : s ∈ ⋃ a ∈ (I : Set S), μ.equivClass a := by
      simp only [Set.mem_iUnion, μ.mem_equivClass_iff]
      exact ⟨i, hi, hsi⟩
    rwa [← heq] at hs

/-- The Bourne saturation `Ī = [0]_{σ_I}` coincides with `I` if and only if `I` is
`σ_I`-saturated. -/
theorem rightIdeal_saturation_eq_self_iff (I : RightIdeal S) :
    I.saturation = I ↔ I.IsSaturated I.bourneRightCon := by
  rw [I.isSaturated_def]
  constructor
  · intro hsat s i hsi hi
    rcases (I.bourneRightCon_apply s i).mp hsi with ⟨i₁, hi₁, i₂, hi₂, h⟩
    rw [← hsat, I.mem_saturation_iff]
    exact ⟨i₁, hi₁, i + i₂, I.add_mem hi hi₂, h⟩
  · intro hsat
    ext x
    rw [I.mem_saturation_iff]
    constructor
    · rintro ⟨i₁, hi₁, i₂, hi₂, h⟩
      have hx0 : I.bourneRightCon x 0 :=
        (I.bourneRightCon_apply x 0).mpr ⟨i₁, hi₁, i₂, hi₂, by simpa using h⟩
      exact hsat hx0 I.zero_mem
    · intro hx
      exact ⟨0, I.zero_mem, x, hx, add_zero x⟩

end IdealSaturation

/-! ### Change of scalars along quotient congruences -/

section QuotientChangeOfScalars

variable {S : Type u} {M : Type v} [NonUnitalSemiring S] [AddCommMonoid M]

/-- Pull back a right `T`-semimodule along a non-unital semiring homomorphism `f : S →ₙ+* T`. -/
@[expose, instance_reducible]
def pullbackRightSemimodule {T : Type w} [NonUnitalSemiring T] [RightSemimodule T M]
    (f : S →ₙ+* T) : RightSemimodule S M where
  rsmul m s := rsmul m (f s)
  add_rsmul m₁ m₂ s := add_rsmul m₁ m₂ (f s)
  rsmul_add m s₁ s₂ := by rw [map_add, rsmul_add]
  rsmul_mul m s₁ s₂ := by rw [map_mul, rsmul_mul]
  rsmul_zero m := by rw [map_zero, rsmul_zero]
  zero_rsmul s := zero_rsmul (f s)

@[simp]
theorem pullbackRightSemimodule_rsmul {T : Type w} [NonUnitalSemiring T] [RightSemimodule T M]
    (f : S →ₙ+* T) (m : M) (s : S) :
    @rsmul S M _ _ (pullbackRightSemimodule f) m s = rsmul m (f s) :=
  rfl

/-- Canonical quotient non-unital semiring homomorphism `S →ₙ+* S / ρ`. -/
@[expose]
def ringConMkHom (ρ : RingCon S) : S →ₙ+* ρ.Quotient where
  toFun a := (a : ρ.Quotient)
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp]
theorem ringConMkHom_apply (ρ : RingCon S) (a : S) : ringConMkHom ρ a = (a : ρ.Quotient) :=
  rfl

theorem ringConMkHom_surjective (ρ : RingCon S) : Function.Surjective (ringConMkHom ρ) :=
  fun q ↦ Quot.inductionOn q fun a ↦ ⟨a, rfl⟩

/-- Pulling back a right `S / ρ`-semimodule `M` along `S →ₙ+* S / ρ` yields an `S`-semimodule
whose annihilator contains `ρ`. -/
theorem ringCon_le_ann_of_quotient (ρ : RingCon S) [RightSemimodule ρ.Quotient M] :
    ρ ≤ @ann S M _ _ (pullbackRightSemimodule (ringConMkHom ρ)) := by
  intro a b hab
  rw [@ann_apply S M _ _ (pullbackRightSemimodule (ringConMkHom ρ))]
  intro m
  have heq : (a : ρ.Quotient) = (b : ρ.Quotient) := Quotient.sound hab
  rw [pullbackRightSemimodule_rsmul, pullbackRightSemimodule_rsmul, ringConMkHom_apply,
    ringConMkHom_apply, heq]

private def liftSubsemimoduleOfSurjective {T : Type w} [NonUnitalSemiring T]
    [RightSemimodule T M] (f : S →ₙ+* T) (hf : Function.Surjective f)
    (N : @RightSubsemimodule S M _ _ (pullbackRightSemimodule f)) : RightSubsemimodule T M :=
  let _ : RightSemimodule S M := pullbackRightSemimodule f
  { carrier := N
    zero_mem' := N.zero_mem
    add_mem' := fun h₁ h₂ ↦ N.add_mem h₁ h₂
    rsmul_mem' := fun t hm ↦ by
      rcases hf t with ⟨s, rfl⟩
      exact N.rsmul_mem s hm }

private def comapSubsemimodule {T : Type w} [NonUnitalSemiring T]
    [RightSemimodule T M] (f : S →ₙ+* T) (N : RightSubsemimodule T M) :
    @RightSubsemimodule S M _ _ (pullbackRightSemimodule f) :=
  let _ : RightSemimodule S M := pullbackRightSemimodule f
  { carrier := N
    zero_mem' := N.zero_mem
    add_mem' := fun h₁ h₂ ↦ N.add_mem h₁ h₂
    rsmul_mem' := fun s hm ↦ N.rsmul_mem (f s) hm }

private theorem isMinimalSemimodule_iff_comap_of_surjective {T : Type w} [NonUnitalSemiring T]
    [RightSemimodule T M] (f : S →ₙ+* T) (hf : Function.Surjective f) :
    IsMinimalSemimodule T M ↔ @IsMinimalSemimodule S M _ _ (pullbackRightSemimodule f) := by
  rw [isMinimalSemimodule_def, isMinimalSemimodule_def]
  constructor
  · rintro ⟨⟨m₀, t₀, hm₀t₀⟩, hsub⟩
    rcases hf t₀ with ⟨s₀, rfl⟩
    refine ⟨⟨m₀, s₀, hm₀t₀⟩, fun N ↦ ?_⟩
    rcases hsub (liftSubsemimoduleOfSurjective f hf N) with hbot | htop
    · left
      apply @RightSubsemimodule.ext S M _ _ (pullbackRightSemimodule f)
      intro m
      exact Iff.of_eq (congrArg (fun K : RightSubsemimodule T M ↦ m ∈ K) hbot)
    · right
      apply @RightSubsemimodule.ext S M _ _ (pullbackRightSemimodule f)
      intro m
      exact Iff.of_eq (congrArg (fun K : RightSubsemimodule T M ↦ m ∈ K) htop)
  · rintro ⟨⟨m₀, s₀, hm₀s₀⟩, hsub⟩
    refine ⟨⟨m₀, f s₀, hm₀s₀⟩, fun N ↦ ?_⟩
    rcases hsub (comapSubsemimodule f N) with hbot | htop
    · left
      ext m
      exact Iff.of_eq (congrArg
        (fun K : @RightSubsemimodule S M _ _ (pullbackRightSemimodule f) ↦ m ∈ K) hbot)
    · right
      ext m
      exact Iff.of_eq (congrArg
        (fun K : @RightSubsemimodule S M _ _ (pullbackRightSemimodule f) ↦ m ∈ K) htop)

private def liftSemimoduleConOfSurjective {T : Type w} [NonUnitalSemiring T]
    [RightSemimodule T M] (f : S →ₙ+* T) (hf : Function.Surjective f)
    (θ : @RightSemimoduleCon S M _ _ (pullbackRightSemimodule f)) : RightSemimoduleCon T M :=
  let _ : RightSemimodule S M := pullbackRightSemimodule f
  { toAddCon := θ.toAddCon
    rsmul' := fun t hm ↦ by
      rcases hf t with ⟨s, rfl⟩
      exact θ.rsmul_compat s hm }

private def comapSemimoduleCon {T : Type w} [NonUnitalSemiring T]
    [RightSemimodule T M] (f : S →ₙ+* T) (θ : RightSemimoduleCon T M) :
    @RightSemimoduleCon S M _ _ (pullbackRightSemimodule f) :=
  let _ : RightSemimodule S M := pullbackRightSemimodule f
  { toAddCon := θ.toAddCon
    rsmul' := fun s hm ↦ θ.rsmul_compat (f s) hm }

private theorem isSimpleSemimodule_iff_comap_of_surjective {T : Type w} [NonUnitalSemiring T]
    [RightSemimodule T M] (f : S →ₙ+* T) (hf : Function.Surjective f) :
    IsSimpleSemimodule T M ↔ @IsSimpleSemimodule S M _ _ (pullbackRightSemimodule f) := by
  rw [isSimpleSemimodule_def, isSimpleSemimodule_def,
    isMinimalSemimodule_iff_comap_of_surjective f hf]
  refine and_congr_right fun _ ↦ ⟨fun hcon θ ↦ ?_, fun hcon θ ↦ ?_⟩
  · rcases hcon (liftSemimoduleConOfSurjective f hf θ) with hbot | htop
    · left
      apply @RightSemimoduleCon.ext S M _ _ (pullbackRightSemimodule f)
      intro m₁ m₂
      exact Iff.of_eq (congrArg (fun φ : RightSemimoduleCon T M ↦ φ m₁ m₂) hbot)
    · right
      apply @RightSemimoduleCon.ext S M _ _ (pullbackRightSemimodule f)
      intro m₁ m₂
      exact Iff.of_eq (congrArg (fun φ : RightSemimoduleCon T M ↦ φ m₁ m₂) htop)
  · rcases hcon (comapSemimoduleCon f θ) with hbot | htop
    · left
      ext m₁ m₂
      exact Iff.of_eq (congrArg
        (fun φ : @RightSemimoduleCon S M _ _ (pullbackRightSemimodule f) ↦ φ m₁ m₂) hbot)
    · right
      ext m₁ m₂
      exact Iff.of_eq (congrArg
        (fun φ : @RightSemimoduleCon S M _ _ (pullbackRightSemimodule f) ↦ φ m₁ m₂) htop)

/-- A right `S / ρ`-semimodule `M` is minimal if and only if it is minimal as a right
`S`-semimodule via `S →ₙ+* S / ρ`. -/
theorem quotient_isMinimal_iff_comap (ρ : RingCon S) [RightSemimodule ρ.Quotient M] :
    IsMinimalSemimodule ρ.Quotient M ↔
      @IsMinimalSemimodule S M _ _ (pullbackRightSemimodule (ringConMkHom ρ)) :=
  isMinimalSemimodule_iff_comap_of_surjective (ringConMkHom ρ) (ringConMkHom_surjective ρ)

/-- A right `S / ρ`-semimodule `M` is simple if and only if it is simple as a right
`S`-semimodule via `S →ₙ+* S / ρ`. -/
theorem quotient_isSimple_iff_comap (ρ : RingCon S) [RightSemimodule ρ.Quotient M] :
    IsSimpleSemimodule ρ.Quotient M ↔
      @IsSimpleSemimodule S M _ _ (pullbackRightSemimodule (ringConMkHom ρ)) :=
  isSimpleSemimodule_iff_comap_of_surjective (ringConMkHom ρ) (ringConMkHom_surjective ρ)

/-- Given a right `S`-semimodule `M` and a two-sided congruence `ρ ≤ ann_S(M)`, descend the
scalar action to `S / ρ` via `m · [s]_ρ = m · s`. -/
@[expose, instance_reducible]
def RightSemimodule.descend (ρ : RingCon S) [RightSemimodule S M] (hρ : ρ ≤ ann S M) :
    RightSemimodule ρ.Quotient M where
  rsmul m q := Quotient.liftOn' q (fun s ↦ rsmul m s) fun a b hab ↦
    (ann_apply a b).mp (hρ hab) m
  add_rsmul m₁ m₂ q := Quotient.inductionOn' q fun s ↦ add_rsmul m₁ m₂ s
  rsmul_add m q₁ q₂ := Quotient.inductionOn₂' q₁ q₂ fun s₁ s₂ ↦ rsmul_add m s₁ s₂
  rsmul_mul m q₁ q₂ := Quotient.inductionOn₂' q₁ q₂ fun s₁ s₂ ↦ rsmul_mul m s₁ s₂
  rsmul_zero m := rsmul_zero m
  zero_rsmul q := Quotient.inductionOn' q fun s ↦ zero_rsmul s

@[simp]
theorem RightSemimodule.descend_rsmul_coe (ρ : RingCon S) [RightSemimodule S M]
    (hρ : ρ ≤ ann S M) (m : M) (s : S) :
    @rsmul ρ.Quotient M _ _ (RightSemimodule.descend ρ hρ) m (s : ρ.Quotient) = rsmul m s :=
  rfl

/-- Compatibility of annihilators under passing to the quotient `S / ρ` for `ρ ≤ ann_S(M)`. -/
theorem ann_quotient_iff (ρ : RingCon S) [RightSemimodule S M] (hρ : ρ ≤ ann S M) (a b : S) :
    @ann ρ.Quotient M _ _ (RightSemimodule.descend ρ hρ) (a : ρ.Quotient) (b : ρ.Quotient) ↔
      ann S M a b := by
  simp only [ann_apply, RightSemimodule.descend_rsmul_coe]

/-- Bijection between `S`-subsemimodules of `M` and `(S / ρ)`-subsemimodules of `M` when
`ρ ≤ ann_S(M)`. -/
def subsemimodule_quotient_equiv (ρ : RingCon S) [RightSemimodule S M] (hρ : ρ ≤ ann S M) :
    RightSubsemimodule S M ≃
      @RightSubsemimodule ρ.Quotient M _ _ (RightSemimodule.descend ρ hρ) where
  toFun N :=
    let _ : RightSemimodule ρ.Quotient M := RightSemimodule.descend ρ hρ
    { carrier := N
      zero_mem' := N.zero_mem
      add_mem' := fun h₁ h₂ ↦ N.add_mem h₁ h₂
      rsmul_mem' := fun q hm ↦ Quotient.inductionOn' q fun s ↦ N.rsmul_mem s hm }
  invFun N :=
    let _ : RightSemimodule ρ.Quotient M := RightSemimodule.descend ρ hρ
    { carrier := N
      zero_mem' := N.zero_mem
      add_mem' := fun h₁ h₂ ↦ N.add_mem h₁ h₂
      rsmul_mem' := fun s hm ↦ N.rsmul_mem (s : ρ.Quotient) hm }
  left_inv _ := RightSubsemimodule.ext fun _ ↦ Iff.rfl
  right_inv _ :=
    let _ : RightSemimodule ρ.Quotient M := RightSemimodule.descend ρ hρ
    RightSubsemimodule.ext fun _ ↦ Iff.rfl

@[simp]
theorem mem_subsemimodule_quotient_equiv_iff (ρ : RingCon S) [RightSemimodule S M]
    (hρ : ρ ≤ ann S M) (N : RightSubsemimodule S M) (m : M) :
    let _ : RightSemimodule ρ.Quotient M := RightSemimodule.descend ρ hρ
    m ∈ subsemimodule_quotient_equiv ρ hρ N ↔ m ∈ N :=
  Iff.rfl

/-- Bijection between `S`-semimodule congruences on `M` and `(S / ρ)`-semimodule congruences
on `M` when `ρ ≤ ann_S(M)`. -/
def semimoduleCon_quotient_equiv (ρ : RingCon S) [RightSemimodule S M] (hρ : ρ ≤ ann S M) :
    RightSemimoduleCon S M ≃
      @RightSemimoduleCon ρ.Quotient M _ _ (RightSemimodule.descend ρ hρ) where
  toFun θ :=
    let _ : RightSemimodule ρ.Quotient M := RightSemimodule.descend ρ hρ
    { toAddCon := θ.toAddCon
      rsmul' := fun q hm ↦ Quotient.inductionOn' q fun s ↦ θ.rsmul_compat s hm }
  invFun θ :=
    let _ : RightSemimodule ρ.Quotient M := RightSemimodule.descend ρ hρ
    { toAddCon := θ.toAddCon
      rsmul' := fun s hm ↦ θ.rsmul_compat (s : ρ.Quotient) hm }
  left_inv _ := RightSemimoduleCon.ext fun _ _ ↦ Iff.rfl
  right_inv _ :=
    let _ : RightSemimodule ρ.Quotient M := RightSemimodule.descend ρ hρ
    RightSemimoduleCon.ext fun _ _ ↦ Iff.rfl

@[simp]
theorem semimoduleCon_quotient_equiv_apply (ρ : RingCon S) [RightSemimodule S M]
    (hρ : ρ ≤ ann S M) (θ : RightSemimoduleCon S M) (m₁ m₂ : M) :
    let _ : RightSemimodule ρ.Quotient M := RightSemimodule.descend ρ hρ
    semimoduleCon_quotient_equiv ρ hρ θ m₁ m₂ ↔ θ m₁ m₂ :=
  Iff.rfl

/-- Minimality of `M` over `S / ρ` coincides with minimality over `S` when `ρ ≤ ann_S(M)`. -/
theorem isMinimal_quotient_iff (ρ : RingCon S) [RightSemimodule S M] (hρ : ρ ≤ ann S M) :
    @IsMinimalSemimodule ρ.Quotient M _ _ (RightSemimodule.descend ρ hρ) ↔
      IsMinimalSemimodule S M :=
  @quotient_isMinimal_iff_comap S M _ _ ρ (RightSemimodule.descend ρ hρ)

/-- Simplicity of `M` over `S / ρ` coincides with simplicity over `S` when `ρ ≤ ann_S(M)`. -/
theorem isSimple_quotient_iff (ρ : RingCon S) [RightSemimodule S M] (hρ : ρ ≤ ann S M) :
    @IsSimpleSemimodule ρ.Quotient M _ _ (RightSemimodule.descend ρ hρ) ↔
      IsSimpleSemimodule S M :=
  @quotient_isSimple_iff_comap S M _ _ ρ (RightSemimodule.descend ρ hρ)

end QuotientChangeOfScalars

/-! ### Jacobson radical of a non-unital ring -/

section NonUnitalRingRadical

/-- The classical Jacobson radical ideal `J(R)` of a non-unital ring `R`, defined as the
intersection of the annihilators of all minimal right `R`-modules. -/
def ringJacobsonIdeal (R : Type u) [NonUnitalRing R] : TwoSidedIdeal R where
  carrier :=
    {r : R | ∀ (M : Type u) [AddCommMonoid M] [RightSemimodule R M],
      IsMinimalSemimodule R M → ∀ m : M, rsmul m r = 0}
  zero_mem' M _ _ _ m := rsmul_zero m
  add_mem' {a b} ha hb M _ _ hM m := by
    rw [rsmul_add, ha M hM m, hb M hM m, add_zero]
  mul_mem_right' {a} s ha M _ _ hM m := by
    rw [rsmul_mul, ha M hM m, zero_rsmul]
  mul_mem_left' s {a} ha M _ _ hM m := by
    rw [rsmul_mul, ha M hM (rsmul m s)]

@[simp]
theorem mem_ringJacobsonIdeal_iff (R : Type u) [NonUnitalRing R] (r : R) :
    r ∈ ringJacobsonIdeal R ↔
      ∀ (M : Type u) [AddCommMonoid M] [RightSemimodule R M],
        IsMinimalSemimodule R M → ∀ m : M, rsmul m r = 0 :=
  Iff.rfl

/-- For a non-unital ring `R`, `rad_m(R) = rad_s(R)`. -/
theorem nonUnitalRing_radM_eq_radS (R : Type u) [NonUnitalRing R] :
    radM R = radS R := by
  apply RingCon.ext
  intro a b
  rw [radM_apply, radS_apply]
  refine ⟨fun h M _ _ hM ↦ h M hM.isMinimal, fun h M _ _ hM ↦ ?_⟩
  exact h M (nonUnitalRing_isMinimal_iff_isSimple.mp hM)

/-- For a non-unital ring `R`, `rad_s(R)` is the Bourne congruence induced by `J(R)`. -/
theorem nonUnitalRing_radS_eq_bourneRingCon (R : Type u) [NonUnitalRing R] :
    radS R = (ringJacobsonIdeal R).bourneRingCon := by
  apply RingCon.ext
  intro a b
  rw [TwoSidedIdeal.bourneRingCon_apply]
  constructor
  · intro hab
    rw [← nonUnitalRing_radM_eq_radS, radM_apply] at hab
    have hdiff : a - b ∈ ringJacobsonIdeal R := by
      rw [mem_ringJacobsonIdeal_iff]
      intro M _ _ hM m
      have hmab : rsmul m a = rsmul m b := (ann_apply a b).mp (hab M hM) m
      rcases nonUnitalRing_minimal_add_inv hM (rsmul m b) with ⟨n, hn⟩
      calc
        rsmul m (a - b) = rsmul m (a - b) + 0 := (add_zero _).symm
        _ = rsmul m (a - b) + (rsmul m b + n) := by rw [hn]
        _ = (rsmul m (a - b) + rsmul m b) + n := (add_assoc _ _ _).symm
        _ = rsmul m (a - b + b) + n := by rw [rsmul_add]
        _ = rsmul m a + n := by rw [sub_add_cancel]
        _ = rsmul m b + n := by rw [hmab]
        _ = 0 := hn
    exact ⟨0, (ringJacobsonIdeal R).zero_mem, a - b, hdiff, by rw [add_zero, add_sub_cancel]⟩
  · rintro ⟨i₁, hi₁, i₂, hi₂, heq⟩
    rw [radS_apply]
    intro M _ _ hM
    rw [ann_apply]
    intro m
    have hi₁m : rsmul m i₁ = 0 := (mem_ringJacobsonIdeal_iff R i₁).mp hi₁ M hM.isMinimal m
    have hi₂m : rsmul m i₂ = 0 := (mem_ringJacobsonIdeal_iff R i₂).mp hi₂ M hM.isMinimal m
    calc
      rsmul m a = rsmul m a + rsmul m i₁ := by rw [hi₁m, add_zero]
      _ = rsmul m (a + i₁) := (rsmul_add m a i₁).symm
      _ = rsmul m (b + i₂) := by rw [heq]
      _ = rsmul m b + rsmul m i₂ := rsmul_add m b i₂
      _ = rsmul m b := by rw [hi₂m, add_zero]

/-- The zero class of `rad_s(R)` in a non-unital ring `R` is the Jacobson radical ideal `J(R)`. -/
theorem nonUnitalRing_zero_class_radS (R : Type u) [NonUnitalRing R] (r : R) :
    radS R r 0 ↔ r ∈ ringJacobsonIdeal R := by
  rw [radS_apply, mem_ringJacobsonIdeal_iff]
  constructor
  · intro h M _ _ hM m
    have h0 := (ann_apply r 0).mp (h M (nonUnitalRing_isMinimal_iff_isSimple.mp hM)) m
    simpa [rsmul_zero] using h0
  · intro h M _ _ hM
    rw [ann_apply]
    intro m
    rw [rsmul_zero]
    exact h M hM.isMinimal m

end NonUnitalRingRadical

/-! ### Hoehnke radical property -/

section HoehnkeRadical

/-- For any surjective homomorphism `f : S →ₙ+* T`, `f(rad_m(S)) ⊆ rad_m(T)`. -/
theorem surjective_map_radM_le {S T : Type u} [NonUnitalSemiring S] [NonUnitalSemiring T]
    (f : S →ₙ+* T) (hf : Function.Surjective f) (a b : S) (hab : radM S a b) :
    radM T (f a) (f b) := by
  rw [radM_apply] at hab ⊢
  intro M _ _ hM
  have hMS : @IsMinimalSemimodule S M _ _ (pullbackRightSemimodule f) :=
    (isMinimalSemimodule_iff_comap_of_surjective f hf).mp hM
  rw [ann_apply]
  intro m
  have h := (@ann_apply S M _ _ (pullbackRightSemimodule f) a b).mp
    (@hab M _ (pullbackRightSemimodule f) hMS) m
  simpa using h

/-- For any surjective homomorphism `f : S →ₙ+* T`, `f(rad_s(S)) ⊆ rad_s(T)`. -/
theorem surjective_map_radS_le {S T : Type u} [NonUnitalSemiring S] [NonUnitalSemiring T]
    (f : S →ₙ+* T) (hf : Function.Surjective f) (a b : S) (hab : radS S a b) :
    radS T (f a) (f b) := by
  rw [radS_apply] at hab ⊢
  intro M _ _ hM
  have hMS : @IsSimpleSemimodule S M _ _ (pullbackRightSemimodule f) :=
    (isSimpleSemimodule_iff_comap_of_surjective f hf).mp hM
  rw [ann_apply]
  intro m
  have h := (@ann_apply S M _ _ (pullbackRightSemimodule f) a b).mp
    (@hab M _ (pullbackRightSemimodule f) hMS) m
  simpa using h

/-- Idempotence of `rad_m` on quotients: `rad_m(S / rad_m(S)) = Δ`. -/
theorem radM_quotient_radM (S : Type u) [NonUnitalSemiring S] :
    radM (radM S).Quotient = ⊥ := by
  apply RingCon.ext
  intro q₁ q₂
  refine Quotient.inductionOn₂' q₁ q₂ fun a b ↦ ?_
  change radM (radM S).Quotient (a : (radM S).Quotient) (b : (radM S).Quotient) ↔
    (a : (radM S).Quotient) = (b : (radM S).Quotient)
  rw [RingCon.eq]
  constructor
  · intro hab
    rw [radM_apply]
    intro M _ _ hM
    have hle : radM S ≤ ann S M := fun x y hxy ↦ (radM_apply x y).mp hxy M hM
    have hMQ : @IsMinimalSemimodule (radM S).Quotient M _ _
        (RightSemimodule.descend (radM S) hle) :=
      (isMinimal_quotient_iff (radM S) hle).mpr hM
    have hM_ann := (@radM_apply (radM S).Quotient _ (a : (radM S).Quotient)
      (b : (radM S).Quotient)).mp hab
    have hannQ := @hM_ann M _ (RightSemimodule.descend (radM S) hle) hMQ
    exact (ann_quotient_iff (radM S) hle a b).mp hannQ
  · intro hab
    have heq : (a : (radM S).Quotient) = (b : (radM S).Quotient) := Quotient.sound hab
    rw [heq]
    exact (radM (radM S).Quotient).refl _

/-- Idempotence of `rad_s` on quotients: `rad_s(S / rad_s(S)) = Δ`. -/
theorem radS_quotient_radS (S : Type u) [NonUnitalSemiring S] :
    radS (radS S).Quotient = ⊥ := by
  apply RingCon.ext
  intro q₁ q₂
  refine Quotient.inductionOn₂' q₁ q₂ fun a b ↦ ?_
  change radS (radS S).Quotient (a : (radS S).Quotient) (b : (radS S).Quotient) ↔
    (a : (radS S).Quotient) = (b : (radS S).Quotient)
  rw [RingCon.eq]
  constructor
  · intro hab
    rw [radS_apply]
    intro M _ _ hM
    have hle : radS S ≤ ann S M := fun x y hxy ↦ (radS_apply x y).mp hxy M hM
    have hMQ : @IsSimpleSemimodule (radS S).Quotient M _ _
        (RightSemimodule.descend (radS S) hle) :=
      (isSimple_quotient_iff (radS S) hle).mpr hM
    have hM_ann := (@radS_apply (radS S).Quotient _ (a : (radS S).Quotient)
      (b : (radS S).Quotient)).mp hab
    have hannQ := @hM_ann M _ (RightSemimodule.descend (radS S) hle) hMQ
    exact (ann_quotient_iff (radS S) hle a b).mp hannQ
  · intro hab
    have heq : (a : (radS S).Quotient) = (b : (radS S).Quotient) := Quotient.sound hab
    rw [heq]
    exact (radS (radS S).Quotient).refl _

end HoehnkeRadical

/-! ### Boolean group semirings (Example 3.4) -/

section BooleanGroupSemiring

local instance instAddLeftMonoUnit : AddLeftMono Unit where
  elim _ _ _ _ := le_rfl

local instance instAddRightMonoUnit : AddRightMono Unit where
  elim _ _ _ _ := le_rfl

private theorem booleanSemifield_eq_zero_or_one (b : BooleanSemifield) : b = 0 ∨ b = 1 := by
  cases h : MaxTropical.untrop b with
  | bot => exact Or.inl (MaxTropical.untrop_injective h)
  | coe u =>
    cases u
    exact Or.inr (MaxTropical.untrop_injective h)

/-- The augmentation homomorphism `ε : 𝔹[G] →+* 𝔹` sending `∑ g, x_g g` to `∑ g, x_g`. -/
@[expose]
noncomputable def augHom (G : Type u) [Group G] :
    MonoidAlgebra BooleanSemifield G →+* BooleanSemifield :=
  MonoidAlgebra.liftNCRingHom (RingHom.id BooleanSemifield) (1 : G →* BooleanSemifield)
    fun _ _ ↦ Commute.one_right _

@[simp]
theorem augHom_single (G : Type u) [Group G] (g : G) (b : BooleanSemifield) :
    augHom G (MonoidAlgebra.single g b) = b := by
  rw [augHom, MonoidAlgebra.liftNCRingHom_single]
  simp

/-- Formula for the augmentation homomorphism on a finite group as the sum of coefficients. -/
theorem augHom_apply (G : Type u) [Group G] [Fintype G] (x : MonoidAlgebra BooleanSemifield G) :
    augHom G x = ∑ g : G, x.coeff g := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z ihy ihz => simp [map_add, ihy, ihz, Finset.sum_add_distrib]
  | single g b =>
    rw [augHom_single]
    simp

/-- The trivial right `𝔹[G]`-semimodule structure on `𝔹`, with action `b · x = b * ε(x)`. -/
@[expose, instance_reducible]
noncomputable def trivialBooleanSemimodule (G : Type u) [Group G] :
    RightSemimodule (MonoidAlgebra BooleanSemifield G) BooleanSemifield where
  rsmul b x := b * augHom G x
  add_rsmul b₁ b₂ x := add_mul b₁ b₂ (augHom G x)
  rsmul_add b x₁ x₂ := by rw [map_add, mul_add]
  rsmul_mul b x₁ x₂ := by rw [map_mul, mul_assoc]
  rsmul_zero b := by rw [map_zero, mul_zero]
  zero_rsmul x := zero_mul (augHom G x)

@[simp]
theorem trivialBooleanSemimodule_rsmul (G : Type u) [Group G] (b : BooleanSemifield)
    (x : MonoidAlgebra BooleanSemifield G) :
    @rsmul (MonoidAlgebra BooleanSemifield G) BooleanSemifield _ _
      (trivialBooleanSemimodule G) b x = b * augHom G x :=
  rfl

/-- The trivial `𝔹[G]`-semimodule `𝔹` is simple. -/
theorem trivialBooleanSemimodule_isSimple (G : Type u) [Group G] :
    @IsSimpleSemimodule (MonoidAlgebra BooleanSemifield G) BooleanSemifield _ _
      (trivialBooleanSemimodule G) := by
  let _ : RightSemimodule (MonoidAlgebra BooleanSemifield G) BooleanSemifield :=
    trivialBooleanSemimodule G
  rw [isSimpleSemimodule_def, isMinimalSemimodule_def]
  refine ⟨⟨⟨1, MonoidAlgebra.single 1 1, ?_⟩, fun N ↦ ?_⟩, fun θ ↦ ?_⟩
  · rw [trivialBooleanSemimodule_rsmul, augHom_single, mul_one]
    exact one_ne_zero
  · by_cases h1 : (1 : BooleanSemifield) ∈ N
    · right
      ext b
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      rcases booleanSemifield_eq_zero_or_one b with rfl | rfl
      · exact N.zero_mem
      · exact h1
    · left
      ext b
      refine ⟨fun hb ↦ ?_, fun hb ↦ hb ▸ N.zero_mem⟩
      rcases booleanSemifield_eq_zero_or_one b with rfl | rfl
      · rfl
      · exact absurd hb h1
  · by_cases h01 : θ (0 : BooleanSemifield) (1 : BooleanSemifield)
    · right
      ext b₁ b₂
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      have hb₁ : θ b₁ (0 : BooleanSemifield) := by
        rcases booleanSemifield_eq_zero_or_one b₁ with rfl | rfl
        · exact θ.refl (0 : BooleanSemifield)
        · exact θ.symm h01
      have hb₂ : θ b₂ (0 : BooleanSemifield) := by
        rcases booleanSemifield_eq_zero_or_one b₂ with rfl | rfl
        · exact θ.refl (0 : BooleanSemifield)
        · exact θ.symm h01
      exact θ.trans hb₁ (θ.symm hb₂)
    · left
      ext b₁ b₂
      refine ⟨fun h12 ↦ ?_, fun h12 ↦ h12 ▸ θ.refl b₁⟩
      rcases booleanSemifield_eq_zero_or_one b₁ with rfl | rfl <;>
        rcases booleanSemifield_eq_zero_or_one b₂ with rfl | rfl
      · rfl
      · exact absurd h12 h01
      · exact absurd (θ.symm h12) h01
      · rfl

private theorem monoidAlgebra_boolean_add_self (G : Type u) [Group G]
    (x : MonoidAlgebra BooleanSemifield G) : x + x = x := by
  ext g
  simp

private theorem rightSemimoduleEquivTransferSimple {S : Type u} {M : Type v} {N : Type w}
    [NonUnitalSemiring S] [AddCommMonoid M] [AddCommMonoid N]
    [RightSemimodule S M] [RightSemimodule S N]
    (e : RightSemimoduleEquiv S M N) (hN : IsSimpleSemimodule S N) :
    IsSimpleSemimodule S M := by
  rw [isSimpleSemimodule_def, isMinimalSemimodule_def] at hN ⊢
  rcases hN with ⟨⟨⟨n₀, s₀, hn₀s₀⟩, hsub⟩, hcon⟩
  refine ⟨⟨⟨e.symm n₀, s₀, ?_⟩, fun K ↦ ?_⟩, fun θ ↦ ?_⟩
  · intro h0
    apply hn₀s₀
    have h1 := congrArg e h0
    rw [e.map_rsmul, e.apply_symm_apply, e.map_zero] at h1
    exact h1
  · let K' : RightSubsemimodule S N :=
      { carrier := {n : N | e.symm n ∈ K}
        zero_mem' := by
          change e.symm 0 ∈ K
          rw [e.symm.map_zero]
          exact K.zero_mem
        add_mem' := fun {n₁ n₂} h₁ h₂ ↦ by
          change e.symm (n₁ + n₂) ∈ K
          rw [e.symm.map_add]
          exact K.add_mem h₁ h₂
        rsmul_mem' := fun {n} s hn ↦ by
          change e.symm (rsmul n s) ∈ K
          rw [e.symm.map_rsmul]
          exact K.rsmul_mem s hn }
    rcases hsub K' with hbot | htop
    · left
      ext m
      rw [RightSubsemimodule.mem_bot]
      have hm : e m ∈ K' ↔ e m ∈ (⊥ : RightSubsemimodule S N) :=
        Iff.of_eq (congrArg (fun L ↦ e m ∈ L) hbot)
      change e.symm (e m) ∈ K ↔ e m = 0 at hm
      rw [e.symm_apply_apply] at hm
      refine ⟨fun hK ↦ ?_, fun h0 ↦ h0 ▸ K.zero_mem⟩
      calc
        m = e.symm (e m) := (e.symm_apply_apply m).symm
        _ = e.symm 0 := by rw [hm.mp hK]
        _ = 0 := e.symm.map_zero
    · right
      ext m
      simp only [RightSubsemimodule.mem_top, iff_true]
      have hm : e m ∈ K' := htop ▸ RightSubsemimodule.mem_top (e m)
      change e.symm (e m) ∈ K at hm
      rwa [e.symm_apply_apply] at hm
  · let θ' : RightSemimoduleCon S N :=
      { r := fun n₁ n₂ ↦ θ (e.symm n₁) (e.symm n₂)
        iseqv := ⟨fun _ ↦ θ.refl _, fun h ↦ θ.symm h, fun h₁ h₂ ↦ θ.trans h₁ h₂⟩
        add' := fun h₁ h₂ ↦ by
          rw [e.symm.map_add, e.symm.map_add]
          exact θ.add h₁ h₂
        rsmul' := fun s h ↦ by
          rw [e.symm.map_rsmul, e.symm.map_rsmul]
          exact θ.rsmul_compat s h }
    rcases hcon θ' with hbot | htop
    · left
      ext m₁ m₂
      rw [RightSemimoduleCon.bot_apply]
      have hm : θ' (e m₁) (e m₂) ↔ (⊥ : RightSemimoduleCon S N) (e m₁) (e m₂) :=
        Iff.of_eq (congrArg (fun φ ↦ φ (e m₁) (e m₂)) hbot)
      change θ (e.symm (e m₁)) (e.symm (e m₂)) ↔ e m₁ = e m₂ at hm
      rw [e.symm_apply_apply, e.symm_apply_apply] at hm
      exact hm.trans e.injective.eq_iff
    · right
      ext m₁ m₂
      refine ⟨fun _ ↦ RightSemimoduleCon.top_apply m₁ m₂, fun _ ↦ ?_⟩
      have hm : θ' (e m₁) (e m₂) := htop ▸ RightSemimoduleCon.top_apply (e m₁) (e m₂)
      change θ (e.symm (e m₁)) (e.symm (e m₂)) at hm
      rwa [e.symm_apply_apply, e.symm_apply_apply] at hm

/-- For a finite group `G`, every minimal right `𝔹[G]`-semimodule is isomorphic to the trivial
`𝔹[G]`-semimodule `𝔹`. -/
theorem booleanGroupSemiring_minimal_equiv_trivial {G : Type u} [Group G] [Finite G]
    {M : Type v} [AddCommMonoid M] [RightSemimodule (MonoidAlgebra BooleanSemifield G) M]
    (hM : IsMinimalSemimodule (MonoidAlgebra BooleanSemifield G) M) :
    Nonempty
      (@RightSemimoduleEquiv (MonoidAlgebra BooleanSemifield G) M BooleanSemifield _ _ _ _
        (trivialBooleanSemimodule G)) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  rcases isMinimalSemimodule_iff_forall_rsmul.mp hM with ⟨⟨m₀, hm₀⟩, hgen⟩
  have hm_idem : ∀ m : M, m + m = m := by
    intro m
    rcases hgen m₀ hm₀ m with ⟨x, rfl⟩
    rw [← rsmul_add, monoidAlgebra_boolean_add_self]
  have hm_zsf : ∀ m₁ m₂ : M, m₁ + m₂ = 0 → m₁ = 0 ∧ m₂ = 0 := by
    intro m₁ m₂ h12
    have h1 : m₁ = 0 := by
      calc
        m₁ = m₁ + 0 := (add_zero m₁).symm
        _ = m₁ + (m₁ + m₂) := by rw [h12]
        _ = (m₁ + m₁) + m₂ := (add_assoc m₁ m₁ m₂).symm
        _ = m₁ + m₂ := by rw [hm_idem m₁]
        _ = 0 := h12
    exact ⟨h1, by simpa [h1] using h12⟩
  have hm₀_one : rsmul m₀ (1 : MonoidAlgebra BooleanSemifield G) = m₀ := by
    rcases hgen m₀ hm₀ m₀ with ⟨y, hy⟩
    calc
      rsmul m₀ (1 : MonoidAlgebra BooleanSemifield G)
        = rsmul (rsmul m₀ y) 1 := by rw [hy]
      _ = rsmul m₀ (y * 1) := (rsmul_mul m₀ y 1).symm
      _ = rsmul m₀ y := by rw [mul_one]
      _ = m₀ := hy
  let u : M := ∑ g : G, rsmul m₀ (MonoidAlgebra.single g (1 : BooleanSemifield))
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hsplit :
        rsmul m₀ (MonoidAlgebra.single (1 : G) (1 : BooleanSemifield)) +
          ∑ g ∈ Finset.univ.erase (1 : G),
            rsmul m₀ (MonoidAlgebra.single g (1 : BooleanSemifield)) = 0 := by
      rw [Finset.add_sum_erase Finset.univ
        (fun g : G ↦ rsmul m₀ (MonoidAlgebra.single g (1 : BooleanSemifield)))
        (Finset.mem_univ (1 : G))]
      exact hu0
    have h10 := (hm_zsf _ _ hsplit).1
    rw [← MonoidAlgebra.one_def, hm₀_one] at h10
    exact hm₀ h10
  have hu_inv : ∀ h : G, rsmul u (MonoidAlgebra.single h (1 : BooleanSemifield)) = u := by
    intro h
    dsimp only [u]
    have hsum_rsmul : ∀ (s : Finset G) (f : G → M) (x : MonoidAlgebra BooleanSemifield G),
        rsmul (∑ g ∈ s, f g) x = ∑ g ∈ s, rsmul (f g) x := by
      intro s f x
      induction s using Finset.induction_on with
      | empty => simp [zero_rsmul]
      | @insert a s ha ih => rw [Finset.sum_insert ha, add_rsmul, ih, Finset.sum_insert ha]
    rw [hsum_rsmul]
    have hterm : ∀ g : G,
        rsmul (rsmul m₀ (MonoidAlgebra.single g (1 : BooleanSemifield)))
          (MonoidAlgebra.single h (1 : BooleanSemifield)) =
            rsmul m₀ (MonoidAlgebra.single (g * h) (1 : BooleanSemifield)) := by
      intro g
      rw [← rsmul_mul, MonoidAlgebra.single_mul_single, mul_one]
    simp_rw [hterm]
    exact Fintype.sum_bijective (fun g : G ↦ g * h) (Group.mulRight_bijective h) _ _
      fun _ ↦ rfl
  have hu_action : ∀ x : MonoidAlgebra BooleanSemifield G,
      rsmul u x = rsmul u (MonoidAlgebra.single (1 : G) (augHom G x)) := by
    intro x
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp [rsmul_zero]
    | add y z ihy ihz =>
      rw [rsmul_add, ihy, ihz, ← rsmul_add, map_add]
      have hsingle_add :
          MonoidAlgebra.single (1 : G) (augHom G y) +
            MonoidAlgebra.single (1 : G) (augHom G z) =
          MonoidAlgebra.single (1 : G) (augHom G y + augHom G z) := by
        ext g
        simp
      rw [hsingle_add]
    | single g b =>
      rw [augHom_single]
      have hdecomp :
          MonoidAlgebra.single g b = MonoidAlgebra.single g 1 * MonoidAlgebra.single 1 b := by
        rw [MonoidAlgebra.single_mul_single, mul_one, one_mul]
      rw [hdecomp, rsmul_mul, hu_inv g]
  have hm_dichotomy : ∀ m : M, m = 0 ∨ m = u := by
    intro m
    rcases hgen u hu_ne m with ⟨x, rfl⟩
    rw [hu_action x]
    rcases booleanSemifield_eq_zero_or_one (augHom G x) with h0 | h1
    · left
      rw [h0]
      simp [rsmul_zero]
    · right
      rw [h1]
      exact hu_inv (1 : G)
  let _ : RightSemimodule (MonoidAlgebra BooleanSemifield G) BooleanSemifield :=
    trivialBooleanSemimodule G
  refine ⟨
    { toFun := fun m ↦ if m = 0 then 0 else 1
      invFun := fun b ↦ if b = 0 then 0 else u
      left_inv := fun m ↦ by rcases hm_dichotomy m with rfl | rfl <;> simp [hu_ne]
      right_inv := fun b ↦ by
        rcases booleanSemifield_eq_zero_or_one b with rfl | rfl <;> simp [hu_ne]
      map_add' := fun m₁ m₂ ↦ by
        rcases hm_dichotomy m₁ with rfl | rfl <;>
          rcases hm_dichotomy m₂ with rfl | rfl <;>
          simp [hm_idem u, hu_ne]
      map_rsmul' := fun m x ↦ by
        rw [trivialBooleanSemimodule_rsmul]
        rcases hm_dichotomy m with rfl | rfl
        · simp [zero_rsmul]
        · rw [hu_action x]
          rcases booleanSemifield_eq_zero_or_one (augHom G x) with h0 | h1
          · simp [h0, rsmul_zero]
          · have hu1 : rsmul u (MonoidAlgebra.single (1 : G) (1 : BooleanSemifield)) = u :=
              hu_inv (1 : G)
            simp [h1, hu1, hu_ne] }⟩

/-- Over `𝔹[G]` for a finite group `G`, a right semimodule is minimal if and only if it is
simple. -/
theorem booleanGroupSemiring_minimal_iff_simple {G : Type u} [Group G] [Finite G]
    {M : Type v} [AddCommMonoid M] [RightSemimodule (MonoidAlgebra BooleanSemifield G) M] :
    IsMinimalSemimodule (MonoidAlgebra BooleanSemifield G) M ↔
      IsSimpleSemimodule (MonoidAlgebra BooleanSemifield G) M := by
  refine ⟨fun hM ↦ ?_, IsSimpleSemimodule.isMinimal⟩
  rcases booleanGroupSemiring_minimal_equiv_trivial hM with ⟨e⟩
  exact @rightSemimoduleEquivTransferSimple _ M BooleanSemifield _ _ _ _
    (trivialBooleanSemimodule G) e (trivialBooleanSemimodule_isSimple G)

@[instance_reducible]
private noncomputable def uliftTrivialBooleanSemimodule (G : Type u) [Group G] :
    RightSemimodule (MonoidAlgebra BooleanSemifield G) (ULift.{u} BooleanSemifield) where
  rsmul m x := ULift.up (m.down * augHom G x)
  add_rsmul m₁ m₂ x := by ext; exact add_mul m₁.down m₂.down (augHom G x)
  rsmul_add m x₁ x₂ := by
    change ULift.up (m.down * augHom G (x₁ + x₂)) =
      ULift.up (m.down * augHom G x₁ + m.down * augHom G x₂)
    rw [map_add, mul_add]
  rsmul_mul m x₁ x₂ := by
    change ULift.up (m.down * augHom G (x₁ * x₂)) =
      ULift.up ((m.down * augHom G x₁) * augHom G x₂)
    rw [map_mul, mul_assoc]
  rsmul_zero m := by
    change ULift.up (m.down * augHom G 0) = ULift.up 0
    rw [map_zero, mul_zero]
  zero_rsmul x := by ext; exact zero_mul (augHom G x)

private noncomputable def uliftTrivialEquiv (G : Type u) [Group G] :
    @RightSemimoduleEquiv (MonoidAlgebra BooleanSemifield G)
      (ULift.{u} BooleanSemifield) BooleanSemifield _ _ _
      (uliftTrivialBooleanSemimodule G) (trivialBooleanSemimodule G) :=
  let _ : RightSemimodule (MonoidAlgebra BooleanSemifield G) (ULift.{u} BooleanSemifield) :=
    uliftTrivialBooleanSemimodule G
  let _ : RightSemimodule (MonoidAlgebra BooleanSemifield G) BooleanSemifield :=
    trivialBooleanSemimodule G
  { toEquiv := Equiv.ulift
    map_add' := fun _ _ ↦ rfl
    map_rsmul' := fun _ _ ↦ rfl }

/-- For a finite group `G`, `rad_m(𝔹[G])` equals the kernel congruence of the augmentation
homomorphism `ε : 𝔹[G] →+* 𝔹`. -/
theorem booleanGroupSemiring_radM_eq_ker_aug (G : Type u) [Group G] [Finite G] :
    radM (MonoidAlgebra BooleanSemifield G) = RingCon.ker (augHom G) := by
  apply RingCon.ext
  intro x y
  rw [radM_apply, RingCon.ker_apply]
  constructor
  · intro h
    let _ : RightSemimodule (MonoidAlgebra BooleanSemifield G) (ULift.{u} BooleanSemifield) :=
      uliftTrivialBooleanSemimodule G
    have hsimple : @IsSimpleSemimodule (MonoidAlgebra BooleanSemifield G)
        (ULift.{u} BooleanSemifield) _ _ (uliftTrivialBooleanSemimodule G) :=
      @rightSemimoduleEquivTransferSimple _ (ULift.{u} BooleanSemifield) BooleanSemifield _ _ _
        (uliftTrivialBooleanSemimodule G) (trivialBooleanSemimodule G)
        (uliftTrivialEquiv G) (trivialBooleanSemimodule_isSimple G)
    have hann := (@ann_apply (MonoidAlgebra BooleanSemifield G) (ULift.{u} BooleanSemifield) _ _
      (uliftTrivialBooleanSemimodule G) x y).mp
        (@h (ULift.{u} BooleanSemifield) _ (uliftTrivialBooleanSemimodule G)
          hsimple.isMinimal) (ULift.up (1 : BooleanSemifield))
    have h1 := congrArg ULift.down hann
    change (1 : BooleanSemifield) * augHom G x = (1 : BooleanSemifield) * augHom G y at h1
    simpa only [one_mul] using h1
  · intro hxy M _ _ hM
    rw [ann_apply]
    intro m
    rcases booleanGroupSemiring_minimal_equiv_trivial hM with ⟨e⟩
    apply EquivLike.injective e
    rw [@RightSemimoduleEquiv.map_rsmul (MonoidAlgebra BooleanSemifield G) M
      BooleanSemifield _ _ _ _ (trivialBooleanSemimodule G) e,
      @RightSemimoduleEquiv.map_rsmul (MonoidAlgebra BooleanSemifield G) M
      BooleanSemifield _ _ _ _ (trivialBooleanSemimodule G) e,
      trivialBooleanSemimodule_rsmul, trivialBooleanSemimodule_rsmul, hxy]

/-- For a finite group `G`, `rad_s(𝔹[G])` equals the kernel congruence of the augmentation
homomorphism `ε : 𝔹[G] →+* 𝔹`. -/
theorem booleanGroupSemiring_radS_eq_ker_aug (G : Type u) [Group G] [Finite G] :
    radS (MonoidAlgebra BooleanSemifield G) = RingCon.ker (augHom G) := by
  rw [← booleanGroupSemiring_radM_eq_ker_aug G]
  apply RingCon.ext
  intro x y
  rw [radS_apply, radM_apply]
  refine ⟨fun h M _ _ hM ↦ h M (booleanGroupSemiring_minimal_iff_simple.mp hM), ?_⟩
  exact fun h M _ _ hM ↦ h M hM.isMinimal

/-- Counterexample showing that `(0, 1)` does not lie in `rad_m(𝔹[G])` for a finite group `G`,
because `ε(0) = 0 ≠ 1 = ε(1)`. -/
theorem booleanGroupSemiring_unit_counterexample (G : Type u) [Group G] [Finite G] :
    ¬ radM (MonoidAlgebra BooleanSemifield G) 0 1 := by
  rw [booleanGroupSemiring_radM_eq_ker_aug G, RingCon.ker_apply, map_zero, map_one]
  exact zero_ne_one

/-- For every finite group `G`, `rad_m(𝔹[G]) ≠ ⊤`, showing that the minimal radical congruence on
the Boolean group semiring is strictly smaller than the universal congruence. -/
theorem booleanGroupSemiring_radM_ne_top (G : Type u) [Group G] [Finite G] :
    radM (MonoidAlgebra BooleanSemifield G) ≠ ⊤ := by
  intro htop
  apply booleanGroupSemiring_unit_counterexample G
  rw [htop]
  trivial

end BooleanGroupSemiring

end

end Papers.arxiv_2306_16417
