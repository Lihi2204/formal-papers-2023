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

public import Papers.arxiv_2306_16417.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Regular Congruences and Radicals of Product Semirings

This module formalizes characterizations of minimal and simple right semimodules via `m`-regular
and `s`-regular right congruences, point annihilator right congruences, internal and residual
characterizations of the Jacobson `m`-radical and `s`-radical, semifield and max-plus subsemiring
examples, and product decompositions `rad_m(R × S) = rad_m(R) × rad_m(S)` and
`rad_s(R × S) = rad_s(R) × rad_s(S)`, under standard Lean axioms.

## Main results

- `quotient_isMinimal_of_isMRegular`, `isMinimalSemimodule_iff_exists_mRegular`:
  characterization of minimal right `S`-semimodules as quotients `S / μ` by `m`-regular right
  congruences `μ`.
- `quotient_isSimple_of_isSRegular`, `isSimpleSemimodule_iff_exists_sRegular`:
  characterization of simple right `S`-semimodules as quotients `S / μ` by `s`-regular right
  congruences `μ`.
- `ann_eq_iInf_pointRightCon`, `ann_eq_iInf_pointRightCon_ne_zero`,
  `exists_pointRightCon_eq_of_isRegular`, `pointRightCon_isMRegular`, `pointRightCon_isSRegular`:
  properties of point annihilator right congruences `δ_m`.
- `radM_eq_iInf_mRegular`, `radS_eq_iInf_sRegular`: internal characterizations of `rad_m(S)` and
  `rad_s(S)` as intersections of `m`-regular and `s`-regular right congruences.
- `semifield_bot_isMRegular`, `semifield_radM_eq_bot`, `maxPlusSemifield_radM_eq_bot`:
  `m`-semisimplicity of semifields and the max-plus semifield `ℝ_max`.
- `nonnegMaxPlusSubsemiring`, `nonnegMaxPlusRadCon`, `nonnegMaxPlus_radM_eq`,
  `not_isMSemisimple_nonnegMaxPlus`: explicit computation of `rad_m` on `{-∞} ∪ [0, ∞) ⊆ ℝ_max`,
  showing that a subsemiring of an `m`-semisimple semiring need not be `m`-semisimple.
- `residual_eq_ann_quotient`, `residual_le_of_isRegular`, `radM_eq_iInf_residual`,
  `radS_eq_iInf_residual`: characterization of `rad_m(S)` and `rad_s(S)` as intersections of
  residuals `(ρ : ∇_S)`.
- `RightCon.prod`, `prod_isMRegular_iff`, `prod_isSRegular_iff`, `radM_prod`, `radS_prod`:
  classification of `m`-regular and `s`-regular right congruences on a product semiring `R × S`,
  and decomposition `rad_m(R × S) = rad_m(R) × rad_m(S)` and `rad_s(R × S) = rad_s(R) × rad_s(S)`.
-/

namespace Papers.arxiv_2306_16417

universe u v

public section

/-! ### Helper lemmas for minimal and simple semimodules -/

section Helpers

private theorem minimal_cyclic_eq_top {S : Type u} {M : Type v} [NonUnitalSemiring S]
    [AddCommMonoid M] [RightSemimodule S M] (hM : IsMinimalSemimodule S M) {m : M}
    (hm : m ≠ 0) : RightSubsemimodule.cyclic (S := S) m = ⊤ := by
  rw [isMinimalSemimodule_def] at hM
  let K : RightSubsemimodule S M :=
    { carrier := {x : M | ∀ s : S, rsmul x s = 0}
      zero_mem' := fun s ↦ zero_rsmul s
      add_mem' := fun {x y} hx hy s ↦ by rw [add_rsmul, hx s, hy s, add_zero]
      rsmul_mem' := fun {x} t hx s ↦ by rw [← rsmul_mul, hx (t * s)] }
  have hK : K = ⊥ := by
    rcases hM.2 K with h | h
    · exact h
    · exfalso
      rcases hM.1 with ⟨m₀, s₀, hne⟩
      have hm₀ : m₀ ∈ K := by rw [h]; exact RightSubsemimodule.mem_top m₀
      exact hne (hm₀ s₀)
  have hne_bot : RightSubsemimodule.cyclic (S := S) m ≠ ⊥ := by
    intro hbot
    apply hm
    have hmK : m ∈ K := by
      change ∀ s : S, rsmul m s = 0
      intro s
      have hmem : rsmul m s ∈ (⊥ : RightSubsemimodule S M) := by
        rw [← hbot, RightSubsemimodule.mem_cyclic_iff]
        exact ⟨s, rfl⟩
      exact RightSubsemimodule.mem_bot.mp hmem
    rw [hK, RightSubsemimodule.mem_bot] at hmK
    exact hmK
  rcases hM.2 (RightSubsemimodule.cyclic (S := S) m) with h | h
  · exact absurd h hne_bot
  · exact h

private theorem exists_rsmul_eq_of_isMinimal {S : Type u} {M : Type v} [NonUnitalSemiring S]
    [AddCommMonoid M] [RightSemimodule S M] (hM : IsMinimalSemimodule S M) {m : M}
    (hm : m ≠ 0) (x : M) : ∃ s : S, rsmul m s = x := by
  have hx : x ∈ RightSubsemimodule.cyclic (S := S) m := by
    rw [minimal_cyclic_eq_top hM hm]
    exact RightSubsemimodule.mem_top x
  exact (RightSubsemimodule.mem_cyclic_iff m x).mp hx

private theorem isMinimalSemimodule_of_equiv {S : Type u} {M : Type v} {N : Type*}
    [NonUnitalSemiring S] [AddCommMonoid M] [AddCommMonoid N] [RightSemimodule S M]
    [RightSemimodule S N] (e : RightSemimoduleEquiv S M N) (hM : IsMinimalSemimodule S M) :
    IsMinimalSemimodule S N := by
  rw [isMinimalSemimodule_def] at hM ⊢
  refine ⟨?_, ?_⟩
  · rcases hM.1 with ⟨m, s, hms⟩
    refine ⟨e m, s, fun h0 ↦ hms (e.injective ?_)⟩
    change e (rsmul m s) = e 0
    rw [e.map_rsmul, h0, e.map_zero]
  · intro K
    let L : RightSubsemimodule S M :=
      { carrier := {m : M | e m ∈ K}
        zero_mem' := by change e 0 ∈ K; rw [e.map_zero]; exact K.zero_mem
        add_mem' := fun {a b} ha hb ↦ by
          change e (a + b) ∈ K; rw [e.map_add]; exact K.add_mem ha hb
        rsmul_mem' := fun {a} s ha ↦ by
          change e (rsmul a s) ∈ K; rw [e.map_rsmul]; exact K.rsmul_mem s ha }
    rcases hM.2 L with hL | hL
    · left; ext n
      rw [RightSubsemimodule.mem_bot]
      refine ⟨fun hn ↦ ?_, fun hn ↦ hn ▸ K.zero_mem⟩
      have hmL : e.symm n ∈ L := by change e (e.symm n) ∈ K; rwa [e.apply_symm_apply]
      rw [hL, RightSubsemimodule.mem_bot] at hmL
      calc n = e (e.symm n) := (e.apply_symm_apply n).symm
        _ = e 0 := by rw [hmL]
        _ = 0 := e.map_zero
    · right; ext n
      refine ⟨fun _ ↦ RightSubsemimodule.mem_top n, fun _ ↦ ?_⟩
      have hmL : e.symm n ∈ L := by rw [hL]; exact RightSubsemimodule.mem_top _
      change e (e.symm n) ∈ K at hmL
      rwa [e.apply_symm_apply] at hmL

private theorem isSimpleSemimodule_of_equiv {S : Type u} {M : Type v} {N : Type*}
    [NonUnitalSemiring S] [AddCommMonoid M] [AddCommMonoid N] [RightSemimodule S M]
    [RightSemimodule S N] (e : RightSemimoduleEquiv S M N) (hM : IsSimpleSemimodule S M) :
    IsSimpleSemimodule S N := by
  rw [isSimpleSemimodule_def] at hM ⊢
  refine ⟨isMinimalSemimodule_of_equiv e hM.1, fun θ ↦ ?_⟩
  let η : RightSemimoduleCon S M :=
    { r := fun m₁ m₂ ↦ θ (e m₁) (e m₂)
      iseqv := ⟨fun m ↦ θ.refl (e m), fun h ↦ θ.symm h, fun h₁ h₂ ↦ θ.trans h₁ h₂⟩
      add' := fun {a b c d} h₁ h₂ ↦ by
        rw [e.map_add, e.map_add]; exact θ.add h₁ h₂
      rsmul' := fun {m₁ m₂} s h ↦ by
        rw [e.map_rsmul, e.map_rsmul]; exact θ.rsmul_compat s h }
  rcases hM.2 η with hη | hη
  · left; ext n₁ n₂
    rw [RightSemimoduleCon.bot_apply]
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ θ.refl n₁⟩
    have h1 : η (e.symm n₁) (e.symm n₂) := by
      change θ (e (e.symm n₁)) (e (e.symm n₂)); rwa [e.apply_symm_apply, e.apply_symm_apply]
    rw [hη, RightSemimoduleCon.bot_apply] at h1
    calc n₁ = e (e.symm n₁) := (e.apply_symm_apply n₁).symm
      _ = e (e.symm n₂) := by rw [h1]
      _ = n₂ := e.apply_symm_apply n₂
  · right; ext n₁ n₂
    simp only [RightSemimoduleCon.top_apply, iff_true]
    have h1 : η (e.symm n₁) (e.symm n₂) := by rw [hη]; exact RightSemimoduleCon.top_apply _ _
    change θ (e (e.symm n₁)) (e (e.symm n₂)) at h1
    rwa [e.apply_symm_apply, e.apply_symm_apply] at h1

private noncomputable def pointRightConEquivOfIsMinimal {S : Type u} {M : Type v}
    [NonUnitalSemiring S] [AddCommMonoid M] [RightSemimodule S M]
    (hM : IsMinimalSemimodule S M) {m : M} (hm : m ≠ 0) :
    RightSemimoduleEquiv S (pointRightCon S m).Quotient M := by
  let μ := pointRightCon S m
  let toFun : μ.Quotient → M := fun q ↦
    Quotient.liftOn' q (fun s ↦ rsmul m s) fun a b hab ↦
      (pointRightCon_apply m a b).mp hab
  have hbij : Function.Bijective toFun := by
    refine ⟨fun q₁ q₂ h ↦ ?_, fun x ↦ ?_⟩
    · refine Quotient.inductionOn₂' q₁ q₂ (fun a b hab ↦ Quotient.sound ?_) h
      exact (pointRightCon_apply m a b).mpr hab
    · rcases exists_rsmul_eq_of_isMinimal hM hm x with ⟨s, rfl⟩
      exact ⟨(s : μ.Quotient), rfl⟩
  let equiv := Equiv.ofBijective toFun hbij
  refine
    { toFun := equiv, invFun := equiv.symm, left_inv := equiv.left_inv, right_inv := equiv.right_inv
      map_add' := fun q₁ q₂ ↦ Quotient.inductionOn₂' q₁ q₂ fun a b ↦ rsmul_add m a b
      map_rsmul' := fun q s ↦ Quotient.inductionOn' q fun a ↦ rsmul_mul m a s }

end Helpers

/-! ### Point annihilator right congruences -/

section PointRightCon

/-- The annihilator `ann_S(M)` equals the intersection `⋂_{m ∈ M} δ_m` of all point annihilator
right congruences. -/
theorem ann_eq_iInf_pointRightCon (S : Type u) (M : Type v) [NonUnitalSemiring S]
    [AddCommMonoid M] [RightSemimodule S M] :
    ringConToRightCon (ann S M) = ⨅ m : M, pointRightCon S m := by
  ext a b; simp

/-- The annihilator `ann_S(M)` equals the intersection `⋂_{m ≠ 0} δ_m` over nonzero elements of
`M`. -/
theorem ann_eq_iInf_pointRightCon_ne_zero (S : Type u) (M : Type v) [NonUnitalSemiring S]
    [AddCommMonoid M] [RightSemimodule S M] :
    ringConToRightCon (ann S M) = ⨅ (m : M) (_ : m ≠ 0), pointRightCon S m := by
  ext a b
  simp only [ringConToRightCon_apply, ann_apply, RightCon.iInf_apply, pointRightCon_apply]
  refine ⟨fun h m _ ↦ h m, fun h m ↦ ?_⟩
  by_cases hm : m = 0
  · subst hm; simp [zero_rsmul]
  · exact h m hm

/-- Every regular right congruence `μ` on `S` equals `δ_{[e]_μ}` for any left identity element
`e ∈ S` of `μ`. -/
theorem exists_pointRightCon_eq_of_isRegular {S : Type u} [NonUnitalSemiring S]
    {μ : RightCon S} (hμ : μ.IsRegular) :
    ∃ e : S, pointRightCon S ((e : μ.Quotient)) = μ := by
  rw [RightCon.isRegular_def] at hμ
  rcases hμ with ⟨e, he⟩
  refine ⟨e, RightCon.ext fun s t ↦ ?_⟩
  rw [pointRightCon_apply, RightCon.quotient_rsmul_mk, RightCon.quotient_rsmul_mk]
  have hes : ((e * s : S) : μ.Quotient) = (s : μ.Quotient) := Quotient.sound (he s)
  have het : ((e * t : S) : μ.Quotient) = (t : μ.Quotient) := Quotient.sound (he t)
  rw [hes, het]
  exact ⟨fun h ↦ Quotient.exact h, fun h ↦ Quotient.sound h⟩

/-- If `M` is a minimal right `S`-semimodule and `m ∈ M` is nonzero, then `δ_m` is an
`m`-regular right congruence on `S`. -/
theorem pointRightCon_isMRegular {S : Type u} {M : Type v} [NonUnitalSemiring S]
    [AddCommMonoid M] [RightSemimodule S M] (hM : IsMinimalSemimodule S M)
    (m : M) (hm : m ≠ 0) : (pointRightCon S m).IsMRegular := by
  rw [RightCon.isMRegular_def, RightCon.isRegular_def, RightIdeal.isMaximalSaturated_def]
  refine ⟨?_, RightIdeal.zeroIdeal_isSaturated _, ?_, ?_⟩
  · rcases exists_rsmul_eq_of_isMinimal hM hm m with ⟨a, ha⟩
    exact ⟨a, fun s ↦ by rw [pointRightCon_apply, rsmul_mul, ha]⟩
  · intro htop
    rcases exists_rsmul_eq_of_isMinimal hM hm m with ⟨s, hs⟩
    have hs0 : s ∈ RightIdeal.zeroIdeal (pointRightCon S m) := by
      rw [htop]; exact RightIdeal.mem_top s
    rw [RightIdeal.mem_zeroIdeal_iff, pointRightCon_apply, rsmul_zero, hs] at hs0
    exact hm hs0
  · intro I hIsat hle
    by_cases hI : I = RightIdeal.zeroIdeal (pointRightCon S m)
    · exact Or.inl hI
    · right
      have hex : ∃ x ∈ I, x ∉ RightIdeal.zeroIdeal (pointRightCon S m) := by
        by_contra hall; push Not at hall
        exact hI (RightIdeal.ext fun x ↦ ⟨fun hx ↦ hall x hx, fun hx ↦ hle hx⟩)
      rcases hex with ⟨x, hxI, hx0⟩
      rw [RightIdeal.mem_zeroIdeal_iff, pointRightCon_apply, rsmul_zero] at hx0
      ext s
      refine ⟨fun _ ↦ RightIdeal.mem_top s, fun _ ↦ ?_⟩
      rcases exists_rsmul_eq_of_isMinimal hM hx0 (rsmul m s) with ⟨t, ht⟩
      rw [RightIdeal.isSaturated_def] at hIsat
      exact hIsat ((pointRightCon_apply m s (x * t)).mpr (by rw [rsmul_mul, ht]))
        (I.mul_mem_right t hxI)

/-- If `M` is a simple right `S`-semimodule and `m ∈ M` is nonzero, then `δ_m` is an
`s`-regular right congruence on `S`. -/
theorem pointRightCon_isSRegular {S : Type u} {M : Type v} [NonUnitalSemiring S]
    [AddCommMonoid M] [RightSemimodule S M] (hM : IsSimpleSemimodule S M)
    (m : M) (hm : m ≠ 0) : (pointRightCon S m).IsSRegular := by
  have hmreg := pointRightCon_isMRegular hM.isMinimal m hm
  rw [RightCon.isMRegular_def] at hmreg
  rw [RightCon.isSRegular_def, RightCon.isMaximalRegular_def]
  refine ⟨⟨hmreg.1, ?_, ?_⟩, hmreg.2⟩
  · intro htop
    rcases exists_rsmul_eq_of_isMinimal hM.isMinimal hm m with ⟨s, hs⟩
    have hrel : pointRightCon S m s 0 := by rw [htop]; exact RightCon.top_apply s 0
    rw [pointRightCon_apply, rsmul_zero, hs] at hrel
    exact hm hrel
  · intro φ _ hle
    let φM : RightSemimoduleCon S M :=
      { r := fun x y ↦ ∃ s t : S, rsmul m s = x ∧ rsmul m t = y ∧ φ s t
        iseqv :=
          ⟨fun x ↦ by
             rcases exists_rsmul_eq_of_isMinimal hM.isMinimal hm x with ⟨s, hs⟩
             exact ⟨s, s, hs, hs, φ.refl s⟩,
           fun ⟨s, t, hs, ht, hφ⟩ ↦ ⟨t, s, ht, hs, φ.symm hφ⟩,
           fun ⟨s₁, t₁, hs₁, ht₁, hφ₁⟩ ⟨s₂, t₂, hs₂, ht₂, hφ₂⟩ ↦ by
             have ht₁s₂ : pointRightCon S m t₁ s₂ := by rw [pointRightCon_apply, ht₁, hs₂]
             exact ⟨s₁, t₂, hs₁, ht₂, φ.trans hφ₁ (φ.trans (hle ht₁s₂) hφ₂)⟩⟩
        add' := fun ⟨s₁, t₁, hs₁, ht₁, hφ₁⟩ ⟨s₂, t₂, hs₂, ht₂, hφ₂⟩ ↦
          ⟨s₁ + s₂, t₁ + t₂, by rw [rsmul_add, hs₁, hs₂], by rw [rsmul_add, ht₁, ht₂],
           φ.add hφ₁ hφ₂⟩
        rsmul' := fun c ⟨s, t, hs, ht, hφ⟩ ↦
          ⟨s * c, t * c, by rw [rsmul_mul, hs], by rw [rsmul_mul, ht], φ.mul_right c hφ⟩ }
    rw [isSimpleSemimodule_def] at hM
    rcases hM.2 φM with hbot | htop
    · left; ext a b
      refine ⟨fun hφ ↦ ?_, fun hδ ↦ hle hδ⟩
      have hrel : φM (rsmul m a) (rsmul m b) := ⟨a, b, rfl, rfl, hφ⟩
      rw [hbot, RightSemimoduleCon.bot_apply] at hrel
      exact (pointRightCon_apply m a b).mpr hrel
    · right; ext a b
      simp only [RightCon.top_apply, iff_true]
      have hrel : φM (rsmul m a) (rsmul m b) := by rw [htop]; exact RightSemimoduleCon.top_apply _ _
      rcases hrel with ⟨s, t, hs, ht, hφ⟩
      exact φ.trans (hle ((pointRightCon_apply m a s).mpr hs.symm))
        (φ.trans hφ (hle ((pointRightCon_apply m t b).mpr ht)))

end PointRightCon

/-! ### Quotient characterization of minimal and simple semimodules -/

section QuotientCharacterization

/-- If `μ` is an `m`-regular right congruence on `S`, then `S / μ` is a minimal right
`S`-semimodule. -/
theorem quotient_isMinimal_of_isMRegular {S : Type u} [NonUnitalSemiring S] {μ : RightCon S}
    (hμ : μ.IsMRegular) : IsMinimalSemimodule S μ.Quotient := by
  rw [RightCon.isMRegular_def, RightCon.isRegular_def, RightIdeal.isMaximalSaturated_def] at hμ
  rcases hμ with ⟨⟨e, he⟩, _, hne_top, hmax⟩
  rw [isMinimalSemimodule_def]
  refine ⟨?_, ?_⟩
  · have hex : ∃ s₀ : S, s₀ ∉ RightIdeal.zeroIdeal μ := by
      by_contra hall; push Not at hall
      exact hne_top (RightIdeal.ext fun s ↦ ⟨fun _ ↦ RightIdeal.mem_top s, fun _ ↦ hall s⟩)
    rcases hex with ⟨s₀, hs₀⟩
    refine ⟨(e : μ.Quotient), s₀, fun h0 ↦ hs₀ ?_⟩
    rw [RightCon.quotient_rsmul_mk] at h0
    rw [RightIdeal.mem_zeroIdeal_iff]
    have hes₀ : ((e * s₀ : S) : μ.Quotient) = (s₀ : μ.Quotient) := Quotient.sound (he s₀)
    rw [hes₀] at h0
    exact Quotient.exact h0
  · intro N
    let I : RightIdeal S :=
      { carrier := {s : S | (s : μ.Quotient) ∈ N}
        zero_mem' := N.zero_mem
        add_mem' := fun {a b} ha hb ↦ N.add_mem ha hb
        mul_mem_right' := fun {a} s ha ↦ N.rsmul_mem s ha }
    have hIsat : I.IsSaturated μ := by
      rw [RightIdeal.isSaturated_def]
      intro s i hsi hi
      change (s : μ.Quotient) ∈ N
      have hq : (s : μ.Quotient) = (i : μ.Quotient) := Quotient.sound hsi
      rwa [hq]
    have hle : RightIdeal.zeroIdeal μ ≤ I := by
      intro s hs
      rw [RightIdeal.mem_zeroIdeal_iff] at hs
      change (s : μ.Quotient) ∈ N
      have hq : (s : μ.Quotient) = ((0 : S) : μ.Quotient) := Quotient.sound hs
      rw [hq]
      exact N.zero_mem
    rcases hmax I hIsat hle with hI0 | hItop
    · left; ext q
      rw [RightSubsemimodule.mem_bot]
      refine Quotient.inductionOn' q fun s ↦ ?_
      refine ⟨fun hs ↦ ?_, fun hs ↦ hs ▸ N.zero_mem⟩
      have hsI : s ∈ RightIdeal.zeroIdeal μ := by rw [← hI0]; exact hs
      rw [RightIdeal.mem_zeroIdeal_iff] at hsI
      exact Quotient.sound hsI
    · right; ext q
      refine ⟨fun _ ↦ RightSubsemimodule.mem_top q, fun _ ↦ ?_⟩
      refine Quotient.inductionOn' q fun s ↦ ?_
      have hsI : s ∈ I := by rw [hItop]; exact RightIdeal.mem_top s
      exact hsI

/-- A right `S`-semimodule `M` is minimal if and only if there exists an `m`-regular right
congruence `μ` on `S` such that `S / μ ≃ M`. -/
theorem isMinimalSemimodule_iff_exists_mRegular {S : Type u} {M : Type v}
    [NonUnitalSemiring S] [AddCommMonoid M] [RightSemimodule S M] :
    IsMinimalSemimodule S M ↔
      ∃ μ : RightCon S, μ.IsMRegular ∧ Nonempty (RightSemimoduleEquiv S μ.Quotient M) := by
  refine ⟨fun hM ↦ ?_, fun ⟨μ, hμ, ⟨e⟩⟩ ↦
    isMinimalSemimodule_of_equiv e (quotient_isMinimal_of_isMRegular hμ)⟩
  have hM' := hM
  rw [isMinimalSemimodule_def] at hM'
  rcases hM'.1 with ⟨m₀, s₀, hm₀s₀⟩
  have hm₀ : m₀ ≠ 0 := fun h0 ↦ hm₀s₀ (by rw [h0, zero_rsmul])
  exact ⟨pointRightCon S m₀, pointRightCon_isMRegular hM m₀ hm₀,
    ⟨pointRightConEquivOfIsMinimal hM hm₀⟩⟩

/-- If `μ` is an `s`-regular right congruence on `S`, then `S / μ` is a simple right
`S`-semimodule. -/
theorem quotient_isSimple_of_isSRegular {S : Type u} [NonUnitalSemiring S] {μ : RightCon S}
    (hμ : μ.IsSRegular) : IsSimpleSemimodule S μ.Quotient := by
  have hmreg : μ.IsMRegular := hμ.isMRegular
  rw [RightCon.isSRegular_def, RightCon.isMaximalRegular_def] at hμ
  rcases hμ with ⟨⟨hreg, _, hmax_reg⟩, _⟩
  rw [isSimpleSemimodule_def]
  refine ⟨quotient_isMinimal_of_isMRegular hmreg, fun θ ↦ ?_⟩
  let φ : RightCon S :=
    { r := fun a b ↦ θ (a : μ.Quotient) (b : μ.Quotient)
      iseqv := ⟨fun a ↦ θ.refl _, fun h ↦ θ.symm h, fun h₁ h₂ ↦ θ.trans h₁ h₂⟩
      add' := fun h₁ h₂ ↦ θ.add h₁ h₂
      mul_right' := fun c h ↦ θ.rsmul_compat c h }
  have hμ_le_φ : μ ≤ φ := fun a b hab ↦ by
    change θ (a : μ.Quotient) (b : μ.Quotient)
    have hq : (a : μ.Quotient) = (b : μ.Quotient) := Quotient.sound hab
    rw [hq]
    exact θ.refl _
  have hφ_reg : φ.IsRegular := by
    rw [RightCon.isRegular_def] at hreg ⊢
    rcases hreg with ⟨e, he⟩
    exact ⟨e, fun s ↦ hμ_le_φ (he s)⟩
  rcases hmax_reg φ hφ_reg hμ_le_φ with hφμ | hφtop
  · left; ext q₁ q₂
    rw [RightSemimoduleCon.bot_apply]
    refine Quotient.inductionOn₂' q₁ q₂ fun a b ↦ ?_
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ θ.refl _⟩
    have hab : φ a b := h
    rw [hφμ] at hab
    exact Quotient.sound hab
  · right; ext q₁ q₂
    simp only [RightSemimoduleCon.top_apply, iff_true]
    refine Quotient.inductionOn₂' q₁ q₂ fun a b ↦ ?_
    have hab : φ a b := by rw [hφtop]; exact RightCon.top_apply a b
    exact hab

/-- A right `S`-semimodule `M` is simple if and only if there exists an `s`-regular right
congruence `μ` on `S` such that `S / μ ≃ M`. -/
theorem isSimpleSemimodule_iff_exists_sRegular {S : Type u} {M : Type v}
    [NonUnitalSemiring S] [AddCommMonoid M] [RightSemimodule S M] :
    IsSimpleSemimodule S M ↔
      ∃ μ : RightCon S, μ.IsSRegular ∧ Nonempty (RightSemimoduleEquiv S μ.Quotient M) := by
  refine ⟨fun hM ↦ ?_, fun ⟨μ, hμ, ⟨e⟩⟩ ↦
    isSimpleSemimodule_of_equiv e (quotient_isSimple_of_isSRegular hμ)⟩
  have hmin := hM.isMinimal
  rw [isMinimalSemimodule_def] at hmin
  rcases hmin.1 with ⟨m₀, s₀, hm₀s₀⟩
  have hm₀ : m₀ ≠ 0 := fun h0 ↦ hm₀s₀ (by rw [h0, zero_rsmul])
  exact ⟨pointRightCon S m₀, pointRightCon_isSRegular hM m₀ hm₀,
    ⟨pointRightConEquivOfIsMinimal hM.isMinimal hm₀⟩⟩

end QuotientCharacterization

/-! ### Internal characterization of `rad_m(S)` and `rad_s(S)` -/

section RadicalCharacterizations

/-- Internal characterization of the Jacobson `m`-radical: `rad_m(S) = ⋂_{μ ∈ RC_m(S)} μ`. -/
theorem radM_eq_iInf_mRegular (S : Type u) [NonUnitalSemiring S] :
    ringConToRightCon (radM S) = ⨅ (μ : RightCon S) (_ : μ.IsMRegular), μ := by
  apply le_antisymm
  · refine le_iInf₂ fun μ hμ ↦ ?_
    have hμ' := hμ
    rw [RightCon.isMRegular_def] at hμ'
    rcases exists_pointRightCon_eq_of_isRegular hμ'.1 with ⟨e, he_eq⟩
    have hmin : IsMinimalSemimodule S μ.Quotient := quotient_isMinimal_of_isMRegular hμ
    intro a b hab
    rw [ringConToRightCon_apply, radM_apply] at hab
    rw [← he_eq, pointRightCon_apply]
    exact (ann_apply a b).mp (hab μ.Quotient hmin) ((e : μ.Quotient))
  · intro a b hab
    rw [ringConToRightCon_apply, radM_apply]
    intro M _ _ hM
    rw [← ringConToRightCon_apply, ann_eq_iInf_pointRightCon_ne_zero S M, RightCon.iInf_apply]
    intro m
    rw [RightCon.iInf_apply]
    intro hm
    simp only [RightCon.iInf_apply] at hab
    exact hab (pointRightCon S m) (pointRightCon_isMRegular hM m hm)

/-- Internal characterization of the Jacobson `s`-radical: `rad_s(S) = ⋂_{μ ∈ RC_s(S)} μ`. -/
theorem radS_eq_iInf_sRegular (S : Type u) [NonUnitalSemiring S] :
    ringConToRightCon (radS S) = ⨅ (μ : RightCon S) (_ : μ.IsSRegular), μ := by
  apply le_antisymm
  · refine le_iInf₂ fun μ hμ ↦ ?_
    have hμ' := hμ.isMRegular
    rw [RightCon.isMRegular_def] at hμ'
    rcases exists_pointRightCon_eq_of_isRegular hμ'.1 with ⟨e, he_eq⟩
    have hsimp : IsSimpleSemimodule S μ.Quotient := quotient_isSimple_of_isSRegular hμ
    intro a b hab
    rw [ringConToRightCon_apply, radS_apply] at hab
    rw [← he_eq, pointRightCon_apply]
    exact (ann_apply a b).mp (hab μ.Quotient hsimp) ((e : μ.Quotient))
  · intro a b hab
    rw [ringConToRightCon_apply, radS_apply]
    intro M _ _ hM
    rw [← ringConToRightCon_apply, ann_eq_iInf_pointRightCon_ne_zero S M, RightCon.iInf_apply]
    intro m
    rw [RightCon.iInf_apply]
    intro hm
    simp only [RightCon.iInf_apply] at hab
    exact hab (pointRightCon S m) (pointRightCon_isSRegular hM m hm)

end RadicalCharacterizations

/-! ### Semifields and the nonnegative max-plus subsemiring -/

section Examples

/-- On any semifield `F`, the diagonal right congruence `Δ_F` is `m`-regular. -/
theorem semifield_bot_isMRegular (F : Type u) [Semifield F] :
    (⊥ : RightCon F).IsMRegular := by
  rw [RightCon.isMRegular_def, RightCon.isRegular_def, RightIdeal.isMaximalSaturated_def]
  refine ⟨⟨1, fun s ↦ by simp⟩, RightIdeal.zeroIdeal_isSaturated ⊥, ?_, ?_⟩
  · intro htop
    have h1 : (1 : F) ∈ RightIdeal.zeroIdeal (⊥ : RightCon F) := by
      rw [htop]; exact RightIdeal.mem_top 1
    rw [RightIdeal.mem_zeroIdeal_iff, RightCon.bot_apply] at h1
    exact one_ne_zero h1
  · intro J _ hle
    by_cases hJ : J = RightIdeal.zeroIdeal (⊥ : RightCon F)
    · exact Or.inl hJ
    · right
      have hex : ∃ x ∈ J, x ≠ 0 := by
        by_contra hall; push Not at hall
        apply hJ
        refine RightIdeal.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ hle hx⟩
        rw [RightIdeal.mem_zeroIdeal_iff, RightCon.bot_apply]
        exact hall x hx
      rcases hex with ⟨x, hxJ, hx0⟩
      ext s
      refine ⟨fun _ ↦ RightIdeal.mem_top s, fun _ ↦ ?_⟩
      have hmul : x * (x⁻¹ * s) ∈ J := J.mul_mem_right (x⁻¹ * s) hxJ
      rwa [mul_inv_cancel_left₀ hx0 s] at hmul

/-- Every semifield `F` has `rad_m(F) = Δ_F` and is therefore `m`-semisimple. -/
theorem semifield_radM_eq_bot (F : Type u) [Semifield F] :
    radM F = ⊥ := by
  ext a b
  rw [← ringConToRightCon_apply, radM_eq_iInf_mRegular F]
  simp only [RightCon.iInf_apply]
  refine ⟨fun h ↦ h ⊥ (semifield_bot_isMRegular F), fun hab μ _ ↦ ?_⟩
  rw [RingCon.coe_bot] at hab; subst hab; exact μ.refl a

/-- The max-plus semifield `ℝ_max` satisfies `rad_m(ℝ_max) = Δ_{ℝ_max}`. -/
theorem maxPlusSemifield_radM_eq_bot :
    radM MaxPlusSemifield = ⊥ :=
  semifield_radM_eq_bot MaxPlusSemifield

/-- The subsemiring `S = {-∞} ∪ [0, ∞)` of the max-plus semifield `ℝ_max`. -/
def nonnegMaxPlusSubsemiring : Subsemiring MaxPlusSemifield where
  carrier := {x : MaxPlusSemifield | x = 0 ∨ 1 ≤ x}
  mul_mem' {a b} ha hb := by
    rcases ha with rfl | ha
    · simp
    · rcases hb with rfl | hb
      · simp
      · right; calc (1 : MaxPlusSemifield) = 1 * 1 := (mul_one 1).symm
          _ ≤ a * b := mul_le_mul' ha hb
  one_mem' := Or.inr le_rfl
  add_mem' {a b} ha hb := by
    rcases ha with rfl | ha
    · simpa using hb
    · rcases hb with rfl | hb
      · simpa using Or.inr ha
      · right; exact ha.trans (le_sup_left : a ≤ a + b)
  zero_mem' := Or.inl rfl

@[simp]
theorem mem_nonnegMaxPlusSubsemiring_iff (x : MaxPlusSemifield) :
    x ∈ nonnegMaxPlusSubsemiring ↔ x = 0 ∨ 1 ≤ x :=
  Iff.rfl

/-- The two-sided congruence `([0, ∞) × [0, ∞)) ∪ Δ_S` on `nonnegMaxPlusSubsemiring`, relating
two elements iff they are equal or both nonzero. -/
def nonnegMaxPlusRadCon : RingCon nonnegMaxPlusSubsemiring where
  r x y := x = y ∨ (x ≠ 0 ∧ y ≠ 0)
  iseqv :=
    ⟨fun _ ↦ Or.inl rfl,
     fun h ↦ h.elim (fun heq ↦ Or.inl heq.symm) (fun hne ↦ Or.inr ⟨hne.2, hne.1⟩),
     fun h₁ h₂ ↦ by
       rcases h₁ with rfl | ⟨hx, hy⟩
       · exact h₂
       · rcases h₂ with rfl | ⟨_, hz⟩
         · exact Or.inr ⟨hx, hy⟩
         · exact Or.inr ⟨hx, hz⟩⟩
  add' {w x y z} h₁ h₂ := by
    have hadd0 : ∀ a b : nonnegMaxPlusSubsemiring, a + b = 0 ↔ a = 0 ∧ b = 0 := fun a b ↦ by
      simp only [Subtype.ext_iff, Subsemiring.coe_zero, Subsemiring.coe_add]
      exact sup_eq_bot_iff
    rcases h₁ with rfl | ⟨hw, hx⟩
    · rcases h₂ with rfl | ⟨hy, hz⟩
      · exact Or.inl rfl
      · right; refine ⟨?_, ?_⟩ <;> intro h0 <;> rw [hadd0] at h0
        · exact hy h0.2
        · exact hz h0.2
    · right; refine ⟨?_, ?_⟩ <;> intro h0 <;> rw [hadd0] at h0
      · exact hw h0.1
      · exact hx h0.1
  mul' {w x y z} h₁ h₂ := by
    have hmul0 : ∀ a b : nonnegMaxPlusSubsemiring, a * b = 0 ↔ a = 0 ∨ b = 0 := fun a b ↦ by
      simp only [Subtype.ext_iff, Subsemiring.coe_zero, Subsemiring.coe_mul]
      exact MaxTropical.mul_eq_zero_iff
    rcases h₁ with rfl | ⟨hw, hx⟩
    · rcases h₂ with rfl | ⟨hy, hz⟩
      · exact Or.inl rfl
      · by_cases hw0 : w = 0
        · subst hw0; exact Or.inl rfl
        · right; refine ⟨?_, ?_⟩ <;> intro h0 <;> rw [hmul0] at h0
          · exact h0.elim hw0 hy
          · exact h0.elim hw0 hz
    · rcases h₂ with rfl | ⟨hy, hz⟩
      · by_cases hy0 : y = 0
        · subst hy0; exact Or.inl (by simp)
        · right; refine ⟨?_, ?_⟩ <;> intro h0 <;> rw [hmul0] at h0
          · exact h0.elim hw hy0
          · exact h0.elim hx hy0
      · right; refine ⟨?_, ?_⟩ <;> intro h0 <;> rw [hmul0] at h0
        · exact h0.elim hw hy
        · exact h0.elim hx hz

@[simp]
theorem nonnegMaxPlusRadCon_apply (x y : nonnegMaxPlusSubsemiring) :
    nonnegMaxPlusRadCon x y ↔ x = y ∨ (x ≠ 0 ∧ y ≠ 0) :=
  Iff.rfl

private def nonnegMaxPlusOfNNReal (r : ℝ) (hr : 0 ≤ r) : nonnegMaxPlusSubsemiring :=
  ⟨MaxTropical.trop (r : WithBot ℝ),
    Or.inr (MaxTropical.untrop_le_iff.mp (WithBot.coe_le_coe.mpr hr))⟩

private theorem nonnegMaxPlusOfNNReal_ne_zero (r : ℝ) (hr : 0 ≤ r) :
    nonnegMaxPlusOfNNReal r hr ≠ 0 := by
  intro h
  have h1 : (MaxTropical.trop (r : WithBot ℝ) : MaxPlusSemifield) = 0 := congrArg Subtype.val h
  have h2 : (r : WithBot ℝ) = ⊥ := congrArg MaxTropical.untrop h1
  exact WithBot.coe_ne_bot h2

private theorem nonnegMaxPlus_exists_ofNNReal {x : nonnegMaxPlusSubsemiring} (hx : x ≠ 0) :
    ∃ (r : ℝ) (hr : 0 ≤ r), x = nonnegMaxPlusOfNNReal r hr := by
  have hx1 : (1 : MaxPlusSemifield) ≤ x.1 := by
    rcases x.2 with h0 | h1
    · exact absurd (Subtype.ext h0) hx
    · exact h1
  cases h : MaxTropical.untrop x.1 with
  | bot => exact absurd (Subtype.ext (MaxTropical.untrop_injective h)) hx
  | coe r =>
    have hr : 0 ≤ r := by
      have h1' : ((0 : ℝ) : WithBot ℝ) ≤ (r : WithBot ℝ) := by
        simpa [h] using MaxTropical.untrop_le_iff.mpr hx1
      exact WithBot.coe_le_coe.mp h1'
    refine ⟨r, hr, Subtype.ext (MaxTropical.untrop_injective ?_)⟩
    simp [nonnegMaxPlusOfNNReal, h]

private theorem nonnegMaxPlus_radCon_isMRegular :
    (ringConToRightCon nonnegMaxPlusRadCon).IsMRegular := by
  let ρ₀ := ringConToRightCon nonnegMaxPlusRadCon
  rw [RightCon.isMRegular_def, RightCon.isRegular_def, RightIdeal.isMaximalSaturated_def]
  refine ⟨⟨1, fun s ↦ by simp⟩, RightIdeal.zeroIdeal_isSaturated ρ₀, ?_, ?_⟩
  · intro htop
    have h1 : (1 : nonnegMaxPlusSubsemiring) ∈ RightIdeal.zeroIdeal ρ₀ := by
      rw [htop]; exact RightIdeal.mem_top 1
    rw [RightIdeal.mem_zeroIdeal_iff, ringConToRightCon_apply, nonnegMaxPlusRadCon_apply] at h1
    rcases h1 with h10 | ⟨_, h0⟩
    · exact one_ne_zero h10
    · exact h0 rfl
  · intro J hJsat hle
    by_cases hJ : J = RightIdeal.zeroIdeal ρ₀
    · exact Or.inl hJ
    · right
      have hex : ∃ x ∈ J, x ≠ 0 := by
        by_contra hall; push Not at hall
        apply hJ
        refine RightIdeal.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ hle hx⟩
        rw [RightIdeal.mem_zeroIdeal_iff, ringConToRightCon_apply, nonnegMaxPlusRadCon_apply]
        exact Or.inl (hall x hx)
      rcases hex with ⟨x, hxJ, hx0⟩
      ext s
      refine ⟨fun _ ↦ RightIdeal.mem_top s, fun _ ↦ ?_⟩
      by_cases hs0 : s = 0
      · subst hs0; exact J.zero_mem
      · rw [RightIdeal.isSaturated_def] at hJsat
        exact hJsat ((ringConToRightCon_apply nonnegMaxPlusRadCon s x).mpr (Or.inr ⟨hs0, hx0⟩)) hxJ

private theorem nonnegMaxPlus_radCon_le_of_isMRegular {μ : RightCon nonnegMaxPlusSubsemiring}
    (hμ : μ.IsMRegular) : ringConToRightCon nonnegMaxPlusRadCon ≤ μ := by
  have hμ_copy := hμ
  rw [RightCon.isMRegular_def, RightIdeal.isMaximalSaturated_def] at hμ_copy
  rcases hμ_copy with ⟨_, _, hne_top, hmax⟩
  have hzero : RightIdeal.zeroIdeal μ = ⊥ := by
    ext z
    rw [RightIdeal.mem_zeroIdeal_iff, RightIdeal.mem_bot]
    refine ⟨fun hz0 ↦ ?_, fun hz0 ↦ hz0 ▸ μ.refl 0⟩
    by_contra hz_ne
    have hz1 : (1 : MaxPlusSemifield) ≤ z.1 := by
      rcases z.2 with h0 | h1
      · exact absurd (Subtype.ext h0) hz_ne
      · exact h1
    have h1z : (1 : nonnegMaxPlusSubsemiring) + z = z := Subtype.ext (sup_of_le_right hz1)
    have hμ1z : μ (1 + z) (1 + 0) := μ.add_left 1 hz0
    rw [h1z, add_zero] at hμ1z
    have hμ10 : μ 1 0 := μ.trans (μ.symm hμ1z) hz0
    apply hne_top
    ext s
    refine ⟨fun _ ↦ RightIdeal.mem_top s, fun _ ↦ ?_⟩
    rw [RightIdeal.mem_zeroIdeal_iff]
    simpa [one_mul] using μ.mul_right s hμ10
  have hμ_ne_bot : μ ≠ ⊥ := by
    intro hbot
    let Ipos : RightIdeal nonnegMaxPlusSubsemiring :=
      { carrier := {s : nonnegMaxPlusSubsemiring | s = 0 ∨ (1 : MaxPlusSemifield) < s.1}
        zero_mem' := Or.inl rfl
        add_mem' := fun {a b} ha hb ↦ by
          rcases ha with rfl | ha
          · simpa using hb
          · rcases hb with rfl | hb
            · simpa using Or.inr ha
            · right; exact lt_of_lt_of_le ha (le_sup_left : a.1 ≤ a.1 + b.1)
        mul_mem_right' := fun {a} t ha ↦ by
          rcases ha with rfl | ha
          · simp
          · by_cases ht0 : t = 0
            · subst ht0; simp
            · right
              have ht1 : (1 : MaxPlusSemifield) ≤ t.1 := by
                rcases t.2 with h0 | h1
                · exact absurd (Subtype.ext h0) ht0
                · exact h1
              exact lt_of_lt_of_le ha (by simpa using mul_le_mul' le_rfl ht1) }
    have hIsat : Ipos.IsSaturated μ := by
      rw [RightIdeal.isSaturated_def]
      intro s i hsi hi
      rw [hbot, RightCon.bot_apply] at hsi
      rwa [hsi]
    have hle : RightIdeal.zeroIdeal μ ≤ Ipos := fun s hs ↦ by
      rw [hzero, RightIdeal.mem_bot] at hs; exact Or.inl hs
    rcases hmax Ipos hIsat hle with hI0 | hItop
    · have hw : nonnegMaxPlusOfNNReal 1 zero_le_one ∈ Ipos :=
        Or.inr (MaxTropical.untrop_lt_iff.mp (WithBot.coe_lt_coe.mpr zero_lt_one))
      rw [hI0, hzero, RightIdeal.mem_bot] at hw
      exact nonnegMaxPlusOfNNReal_ne_zero 1 zero_le_one hw
    · have h1 : (1 : nonnegMaxPlusSubsemiring) ∈ Ipos := by rw [hItop]; exact RightIdeal.mem_top 1
      rcases h1 with h10 | h1lt
      · exact one_ne_zero h10
      · exact lt_irrefl (1 : MaxPlusSemifield) h1lt
  have hex_ne : ∃ u v : nonnegMaxPlusSubsemiring, u ≠ 0 ∧ v ≠ 0 ∧ u < v ∧ μ u v := by
    have hex : ∃ u v : nonnegMaxPlusSubsemiring, u ≠ v ∧ μ u v := by
      by_contra hall; push Not at hall
      apply hμ_ne_bot; ext a b; rw [RightCon.bot_apply]
      exact ⟨fun h ↦ by by_contra hne; exact hall a b hne h, fun h ↦ h ▸ μ.refl a⟩
    rcases hex with ⟨u, v, huv_ne, hμuv⟩
    have hu0 : u ≠ 0 := by
      intro hu; subst hu
      have hv0 : v ∈ RightIdeal.zeroIdeal μ := (RightIdeal.mem_zeroIdeal_iff μ).mpr (μ.symm hμuv)
      rw [hzero, RightIdeal.mem_bot] at hv0
      exact huv_ne hv0.symm
    have hv0 : v ≠ 0 := by
      intro hv; subst hv
      have hu0' : u ∈ RightIdeal.zeroIdeal μ := (RightIdeal.mem_zeroIdeal_iff μ).mpr hμuv
      rw [hzero, RightIdeal.mem_bot] at hu0'
      exact huv_ne hu0'
    rcases lt_or_gt_of_ne huv_ne with hlt | hgt
    · exact ⟨u, v, hu0, hv0, hlt, hμuv⟩
    · exact ⟨v, u, hv0, hu0, hgt, μ.symm hμuv⟩
  rcases hex_ne with ⟨u, v, hu0, hv0, huv_lt, hμuv⟩
  rcases nonnegMaxPlus_exists_ofNNReal hu0 with ⟨a, ha, rfl⟩
  rcases nonnegMaxPlus_exists_ofNNReal hv0 with ⟨b, hb, rfl⟩
  have hab : a < b := by
    have h1 : MaxTropical.trop (a : WithBot ℝ) < MaxTropical.trop (b : WithBot ℝ) := huv_lt
    exact WithBot.coe_lt_coe.mp (MaxTropical.untrop_lt_iff.mpr h1)
  set d : ℝ := b - a
  have hd : 0 < d := sub_pos.mpr hab
  let u₀ := nonnegMaxPlusOfNNReal a ha
  let v₀ := nonnegMaxPlusOfNNReal b hb
  let c₀ := nonnegMaxPlusOfNNReal d hd.le
  have hv_eq : u₀ * c₀ = v₀ := by
    apply Subtype.ext; apply MaxTropical.untrop_injective
    simp [u₀, v₀, c₀, nonnegMaxPlusOfNNReal, d, ← WithBot.coe_add, add_sub_cancel]
  have hstep :
      ∀ n : ℕ, μ u₀ (nonnegMaxPlusOfNNReal (a + n • d) (add_nonneg ha (nsmul_nonneg hd.le n))) := by
    intro n
    induction n with
    | zero =>
      have h0 :
          nonnegMaxPlusOfNNReal (a + 0 • d) (add_nonneg ha (nsmul_nonneg hd.le 0)) = u₀ := by
        apply Subtype.ext; simp [u₀, nonnegMaxPlusOfNNReal]
      rw [h0]; exact μ.refl u₀
    | succ n ih =>
      have hmul := μ.mul_right c₀ ih
      rw [hv_eq] at hmul
      have hsucc :
          nonnegMaxPlusOfNNReal (a + n • d) (add_nonneg ha (nsmul_nonneg hd.le n)) * c₀ =
            nonnegMaxPlusOfNNReal (a + (n + 1) • d)
              (add_nonneg ha (nsmul_nonneg hd.le (n + 1))) := by
        apply Subtype.ext; apply MaxTropical.untrop_injective
        simp only [Subsemiring.coe_mul, nonnegMaxPlusOfNNReal, c₀, MaxTropical.untrop_mul,
          MaxTropical.untrop_trop, ← WithBot.coe_add, succ_nsmul, add_assoc]
      rw [hsucc] at hmul
      exact μ.trans hμuv hmul
  have habove : ∀ z : nonnegMaxPlusSubsemiring, u₀ ≤ z → μ u₀ z := by
    intro z huz
    have hz0 : z ≠ 0 := by
      intro hz; rw [hz] at huz
      exact nonnegMaxPlusOfNNReal_ne_zero a ha (Subtype.ext (le_bot_iff.mp huz))
    rcases nonnegMaxPlus_exists_ofNNReal hz0 with ⟨r, hr, rfl⟩
    have har : a ≤ r := by
      have h1 : MaxTropical.trop (a : WithBot ℝ) ≤ MaxTropical.trop (r : WithBot ℝ) := huz
      exact WithBot.coe_le_coe.mp (MaxTropical.untrop_le_iff.mpr h1)
    rcases Archimedean.arch (r - a) hd with ⟨n, hn⟩
    let wn := nonnegMaxPlusOfNNReal (a + n • d) (add_nonneg ha (nsmul_nonneg hd.le n))
    have hzw : nonnegMaxPlusOfNNReal r hr ≤ wn := by
      change MaxTropical.trop (r : WithBot ℝ) ≤ MaxTropical.trop ((a + n • d : ℝ) : WithBot ℝ)
      exact MaxTropical.untrop_le_iff.mp (WithBot.coe_le_coe.mpr (by linarith))
    have hsum1 : u₀ + nonnegMaxPlusOfNNReal r hr = nonnegMaxPlusOfNNReal r hr :=
      Subtype.ext (sup_of_le_right (show u₀.1 ≤ (nonnegMaxPlusOfNNReal r hr).1 from huz))
    have hsum2 : wn + nonnegMaxPlusOfNNReal r hr = wn :=
      Subtype.ext (sup_of_le_left (show (nonnegMaxPlusOfNNReal r hr).1 ≤ wn.1 from hzw))
    have hμ_add := μ.add_right (nonnegMaxPlusOfNNReal r hr) (hstep n)
    rw [hsum1, hsum2] at hμ_add
    exact μ.trans (hstep n) (μ.symm hμ_add)
  let J : RightIdeal nonnegMaxPlusSubsemiring :=
    { carrier := {s : nonnegMaxPlusSubsemiring |
        s = 0 ∨ ∃ z : nonnegMaxPlusSubsemiring, u₀ ≤ z ∧ μ s z}
      zero_mem' := Or.inl rfl
      add_mem' := fun {s₁ s₂} hs₁ hs₂ ↦ by
        rcases hs₁ with rfl | ⟨z₁, huz₁, hμ₁⟩
        · simpa using hs₂
        · rcases hs₂ with rfl | ⟨z₂, huz₂, hμ₂⟩
          · rw [add_zero]; exact Or.inr ⟨z₁, huz₁, hμ₁⟩
          · right; refine ⟨z₁ + z₂, huz₁.trans (le_sup_left : z₁.1 ≤ z₁.1 + z₂.1), μ.add hμ₁ hμ₂⟩
      mul_mem_right' := fun {s} t hs ↦ by
        rcases hs with rfl | ⟨z, huz, hμs⟩
        · simp
        · by_cases ht0 : t = 0
          · subst ht0; simp
          · right
            have ht1 : (1 : MaxPlusSemifield) ≤ t.1 := by
              rcases t.2 with h0 | h1
              · exact absurd (Subtype.ext h0) ht0
              · exact h1
            have huzt : u₀ ≤ z * t := calc
              u₀.1 ≤ z.1 := huz
              _ = z.1 * 1 := (mul_one z.1).symm
              _ ≤ z.1 * t.1 := mul_le_mul' le_rfl ht1
            exact ⟨z * t, huzt, μ.mul_right t hμs⟩ }
  have hJsat : J.IsSaturated μ := by
    rw [RightIdeal.isSaturated_def]
    intro s i hsi hi
    rcases hi with rfl | ⟨z, huz, hiz⟩
    · have hs0 : s ∈ RightIdeal.zeroIdeal μ := (RightIdeal.mem_zeroIdeal_iff μ).mpr hsi
      rw [hzero, RightIdeal.mem_bot] at hs0; exact Or.inl hs0
    · exact Or.inr ⟨z, huz, μ.trans hsi hiz⟩
  have hle : RightIdeal.zeroIdeal μ ≤ J := fun s hs ↦ by
    rw [hzero, RightIdeal.mem_bot] at hs; exact Or.inl hs
  have hJtop : J = ⊤ := by
    rcases hmax J hJsat hle with hJ0 | hJtop
    · exfalso
      have huJ : u₀ ∈ J := Or.inr ⟨u₀, le_rfl, μ.refl u₀⟩
      rw [hJ0, hzero, RightIdeal.mem_bot] at huJ
      exact nonnegMaxPlusOfNNReal_ne_zero a ha huJ
    · exact hJtop
  have h1J : (1 : nonnegMaxPlusSubsemiring) ∈ J := by rw [hJtop]; exact RightIdeal.mem_top 1
  rcases h1J with h10 | ⟨z₁, huz₁, hμ1z₁⟩
  · exact absurd h10 one_ne_zero
  · have hμ1u : μ 1 u₀ := μ.trans hμ1z₁ (μ.symm (habove z₁ huz₁))
    have hall_u : ∀ x : nonnegMaxPlusSubsemiring, x ≠ 0 → μ u₀ x := by
      intro x hx0
      have hx1 : (1 : MaxPlusSemifield) ≤ x.1 := by
        rcases x.2 with h0 | h1
        · exact absurd (Subtype.ext h0) hx0
        · exact h1
      have hux : u₀ ≤ u₀ * x := calc
        u₀.1 = u₀.1 * 1 := (mul_one u₀.1).symm
        _ ≤ u₀.1 * x.1 := mul_le_mul' le_rfl hx1
      have hμxux : μ x (u₀ * x) := by simpa [one_mul] using μ.mul_right x hμ1u
      exact μ.trans (habove (u₀ * x) hux) (μ.symm hμxux)
    intro x y hxy
    rw [ringConToRightCon_apply, nonnegMaxPlusRadCon_apply] at hxy
    rcases hxy with rfl | ⟨hx0, hy0⟩
    · exact μ.refl x
    · exact μ.trans (μ.symm (hall_u x hx0)) (hall_u y hy0)

/-- On the subsemiring `S = {-∞} ∪ [0, ∞)` of `ℝ_max`,
`rad_m(S) = ([0, ∞) × [0, ∞)) ∪ Δ_S`. -/
theorem nonnegMaxPlus_radM_eq :
    radM nonnegMaxPlusSubsemiring = nonnegMaxPlusRadCon := by
  apply RingCon.ext
  intro x y
  rw [← ringConToRightCon_apply, radM_eq_iInf_mRegular nonnegMaxPlusSubsemiring]
  simp only [RightCon.iInf_apply]
  refine ⟨fun h ↦ (ringConToRightCon_apply nonnegMaxPlusRadCon x y).mp
      (h (ringConToRightCon nonnegMaxPlusRadCon) nonnegMaxPlus_radCon_isMRegular),
    fun hxy μ hμ ↦ nonnegMaxPlus_radCon_le_of_isMRegular hμ
      ((ringConToRightCon_apply nonnegMaxPlusRadCon x y).mpr hxy)⟩

/-- The subsemiring `S = {-∞} ∪ [0, ∞)` of the `m`-semisimple max-plus semifield `ℝ_max` is not
`m`-semisimple. -/
theorem not_isMSemisimple_nonnegMaxPlus :
    ¬ IsMSemisimple nonnegMaxPlusSubsemiring := by
  rw [isMSemisimple_iff, nonnegMaxPlus_radM_eq]
  intro hbot
  let w := nonnegMaxPlusOfNNReal 1 zero_le_one
  have hrel : nonnegMaxPlusRadCon 1 w :=
    Or.inr ⟨one_ne_zero, nonnegMaxPlusOfNNReal_ne_zero 1 zero_le_one⟩
  rw [hbot, RingCon.coe_bot] at hrel
  have hval : (1 : MaxPlusSemifield) = MaxTropical.trop ((1 : ℝ) : WithBot ℝ) :=
    congrArg Subtype.val hrel
  have h01 : ((0 : ℝ) : WithBot ℝ) = ((1 : ℝ) : WithBot ℝ) :=
    congrArg MaxTropical.untrop hval
  exact zero_ne_one (WithBot.coe_inj.mp h01)

end Examples

/-! ### Residual characterization of `rad_m(S)` and `rad_s(S)` -/

section Residuals

/-- The residual `(μ : ∇_S)` equals the annihilator `ann_S(S / μ)` for every right congruence
`μ` on `S`. -/
theorem residual_eq_ann_quotient {S : Type u} [NonUnitalSemiring S] (μ : RightCon S) :
    μ.residual = ann S μ.Quotient := by
  ext x y
  rw [RightCon.residual_apply, ann_apply]
  refine ⟨fun h q ↦ ?_, fun h s ↦ ?_⟩
  · refine Quotient.inductionOn' q fun s ↦ ?_
    change rsmul ((s : S) : μ.Quotient) x = rsmul ((s : S) : μ.Quotient) y
    rw [RightCon.quotient_rsmul_mk, RightCon.quotient_rsmul_mk]
    exact Quotient.sound (h s)
  · have hs := h (s : μ.Quotient)
    rw [RightCon.quotient_rsmul_mk, RightCon.quotient_rsmul_mk] at hs
    exact Quotient.exact hs

/-- If `μ` is a regular right congruence on `S`, then `(μ : ∇_S) ⊆ μ`. -/
theorem residual_le_of_isRegular {S : Type u} [NonUnitalSemiring S] {μ : RightCon S}
    (hμ : μ.IsRegular) : ringConToRightCon μ.residual ≤ μ := by
  rw [RightCon.isRegular_def] at hμ
  rcases hμ with ⟨e, he⟩
  intro x y hxy
  rw [ringConToRightCon_apply, RightCon.residual_apply] at hxy
  exact μ.trans (μ.symm (he x)) (μ.trans (hxy e) (he y))

/-- Residual characterization of the Jacobson `m`-radical:
`rad_m(S) = ⋂_{ρ ∈ RC_m(S)} (ρ : ∇_S)`. -/
theorem radM_eq_iInf_residual (S : Type u) [NonUnitalSemiring S] :
    radM S = ⨅ (μ : RightCon S) (_ : μ.IsMRegular), μ.residual := by
  ext x y
  rw [← ringConToRightCon_apply, radM_eq_iInf_mRegular S]
  simp only [RightCon.iInf_apply, RingCon.coe_iInf, iInf_apply, iInf_Prop_eq]
  refine ⟨fun h μ hμ ↦ ?_, fun h μ hμ ↦ ?_⟩
  · rw [RightCon.residual_apply]
    intro s
    have hrad : radM S x y := by
      rw [← ringConToRightCon_apply, radM_eq_iInf_mRegular S]
      simp only [RightCon.iInf_apply]
      exact h
    have hsrad : radM S (s * x) (s * y) := (radM S).mul ((radM S).refl s) hrad
    rw [← ringConToRightCon_apply, radM_eq_iInf_mRegular S] at hsrad
    simp only [RightCon.iInf_apply] at hsrad
    exact hsrad μ hμ
  · have hμ' := hμ
    rw [RightCon.isMRegular_def] at hμ'
    exact residual_le_of_isRegular hμ'.1 ((ringConToRightCon_apply μ.residual x y).mpr (h μ hμ))

/-- Residual characterization of the Jacobson `s`-radical:
`rad_s(S) = ⋂_{ρ ∈ RC_s(S)} (ρ : ∇_S)`. -/
theorem radS_eq_iInf_residual (S : Type u) [NonUnitalSemiring S] :
    radS S = ⨅ (μ : RightCon S) (_ : μ.IsSRegular), μ.residual := by
  ext x y
  rw [← ringConToRightCon_apply, radS_eq_iInf_sRegular S]
  simp only [RightCon.iInf_apply, RingCon.coe_iInf, iInf_apply, iInf_Prop_eq]
  refine ⟨fun h μ hμ ↦ ?_, fun h μ hμ ↦ ?_⟩
  · rw [RightCon.residual_apply]
    intro s
    have hrad : radS S x y := by
      rw [← ringConToRightCon_apply, radS_eq_iInf_sRegular S]
      simp only [RightCon.iInf_apply]
      exact h
    have hsrad : radS S (s * x) (s * y) := (radS S).mul ((radS S).refl s) hrad
    rw [← ringConToRightCon_apply, radS_eq_iInf_sRegular S] at hsrad
    simp only [RightCon.iInf_apply] at hsrad
    exact hsrad μ hμ
  · have hμ' := hμ.isMRegular
    rw [RightCon.isMRegular_def] at hμ'
    exact residual_le_of_isRegular hμ'.1 ((ringConToRightCon_apply μ.residual x y).mpr (h μ hμ))

end Residuals

/-! ### Radicals of product semirings -/

section ProductSemirings

/-- The product right congruence `σ × η` on `R × S`. -/
def RightCon.prod {R : Type*} {S : Type*} [NonUnitalSemiring R] [NonUnitalSemiring S]
    (σ : RightCon R) (η : RightCon S) : RightCon (R × S) where
  r p q := σ p.1 q.1 ∧ η p.2 q.2
  iseqv :=
    ⟨fun p ↦ ⟨σ.refl p.1, η.refl p.2⟩,
     fun h ↦ ⟨σ.symm h.1, η.symm h.2⟩,
     fun h₁ h₂ ↦ ⟨σ.trans h₁.1 h₂.1, η.trans h₁.2 h₂.2⟩⟩
  add' h₁ h₂ := ⟨σ.add h₁.1 h₂.1, η.add h₁.2 h₂.2⟩
  mul_right' c h := ⟨σ.mul_right c.1 h.1, η.mul_right c.2 h.2⟩

@[simp]
theorem RightCon.prod_apply {R : Type*} {S : Type*} [NonUnitalSemiring R] [NonUnitalSemiring S]
    (σ : RightCon R) (η : RightCon S) (p q : R × S) :
    σ.prod η p q ↔ σ p.1 q.1 ∧ η p.2 q.2 :=
  Iff.rfl

private def prodSwapEquiv (R : Type*) (S : Type*) [NonUnitalSemiring R] [NonUnitalSemiring S] :
    R × S ≃+* S × R where
  toFun := Prod.swap
  invFun := Prod.swap
  left_inv := Prod.swap_swap
  right_inv := Prod.swap_swap
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private def RightCon.fst {R : Type*} {S : Type*} [NonUnitalSemiring R] [NonUnitalSemiring S]
    (ρ : RightCon (R × S)) : RightCon R where
  r r₁ r₂ := ∃ s₁ s₂ : S, ρ (r₁, s₁) (r₂, s₂)
  iseqv :=
    ⟨fun r ↦ ⟨0, 0, ρ.refl (r, 0)⟩,
     fun ⟨s₁, s₂, h⟩ ↦ ⟨s₂, s₁, ρ.symm h⟩,
     fun ⟨s₁, s₂, h₁⟩ ⟨t₂, t₃, h₂⟩ ↦ ⟨s₁ + t₂, t₃ + s₂, ρ.trans
       (by simpa using ρ.add_right (0, t₂) h₁)
       (by simpa [add_comm t₂ s₂] using ρ.add_right (0, s₂) h₂)⟩⟩
  add' {r₁ r₂ r₁' r₂'} := fun ⟨s₁, s₂, h₁⟩ ⟨s₁', s₂', h₂⟩ ↦ ⟨s₁ + s₁', s₂ + s₂', ρ.add h₁ h₂⟩
  mul_right' {r₁ r₂} c := fun ⟨s₁, s₂, h⟩ ↦
    ⟨s₁ * 0, s₂ * 0, by simpa using ρ.mul_right (c, 0) h⟩

private def RightCon.snd {R : Type*} {S : Type*} [NonUnitalSemiring R] [NonUnitalSemiring S]
    (ρ : RightCon (R × S)) : RightCon S where
  r s₁ s₂ := ∃ r₁ r₂ : R, ρ (r₁, s₁) (r₂, s₂)
  iseqv :=
    ⟨fun s ↦ ⟨0, 0, ρ.refl (0, s)⟩,
     fun ⟨r₁, r₂, h⟩ ↦ ⟨r₂, r₁, ρ.symm h⟩,
     fun ⟨r₁, r₂, h₁⟩ ⟨t₂, t₃, h₂⟩ ↦ ⟨r₁ + t₂, t₃ + r₂, ρ.trans
       (by simpa using ρ.add_right (t₂, 0) h₁)
       (by simpa [add_comm t₂ r₂] using ρ.add_right (r₂, 0) h₂)⟩⟩
  add' {s₁ s₂ s₁' s₂'} := fun ⟨r₁, r₂, h₁⟩ ⟨r₁', r₂', h₂⟩ ↦ ⟨r₁ + r₁', r₂ + r₂', ρ.add h₁ h₂⟩
  mul_right' {s₁ s₂} c := fun ⟨r₁, r₂, h⟩ ↦
    ⟨r₁ * 0, r₂ * 0, by simpa using ρ.mul_right (0, c) h⟩

private theorem RightCon.fst_isRegular {R : Type*} {S : Type*} [NonUnitalSemiring R]
    [NonUnitalSemiring S] {ρ : RightCon (R × S)} (hρ : ρ.IsRegular) :
    (RightCon.fst ρ).IsRegular := by
  rw [RightCon.isRegular_def] at hρ ⊢
  rcases hρ with ⟨e, he⟩
  exact ⟨e.1, fun r ↦ ⟨e.2 * 0, 0, he (r, 0)⟩⟩

private theorem RightCon.le_fst_prod_snd {R : Type*} {S : Type*} [NonUnitalSemiring R]
    [NonUnitalSemiring S] (ρ : RightCon (R × S)) :
    ρ ≤ (RightCon.fst ρ).prod (RightCon.snd ρ) :=
  fun p q h ↦ ⟨⟨p.2, q.2, h⟩, ⟨p.1, q.1, h⟩⟩

private def RightCon.comapEquiv {A : Type*} {B : Type*} [NonUnitalSemiring A]
    [NonUnitalSemiring B] (e : A ≃+* B) (ρ : RightCon B) : RightCon A where
  r a₁ a₂ := ρ (e a₁) (e a₂)
  iseqv := ⟨fun a ↦ ρ.refl (e a), fun h ↦ ρ.symm h, fun h₁ h₂ ↦ ρ.trans h₁ h₂⟩
  add' h₁ h₂ := by simpa [map_add] using ρ.add h₁ h₂
  mul_right' c h := by simpa [map_mul] using ρ.mul_right (e c) h

@[simp]
private theorem RightCon.comapEquiv_apply {A : Type*} {B : Type*} [NonUnitalSemiring A]
    [NonUnitalSemiring B] (e : A ≃+* B) (ρ : RightCon B) (a₁ a₂ : A) :
    RightCon.comapEquiv e ρ a₁ a₂ ↔ ρ (e a₁) (e a₂) :=
  Iff.rfl

private theorem RightCon.comapEquiv_isRegular {A : Type*} {B : Type*} [NonUnitalSemiring A]
    [NonUnitalSemiring B] (e : A ≃+* B) (ρ : RightCon B) :
    (RightCon.comapEquiv e ρ).IsRegular ↔ ρ.IsRegular := by
  rw [RightCon.isRegular_def, RightCon.isRegular_def]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨e a, fun b ↦ ?_⟩, fun ⟨b, hb⟩ ↦ ⟨e.symm b, fun a ↦ ?_⟩⟩
  · have h := ha (e.symm b)
    change ρ (e (a * e.symm b)) (e (e.symm b)) at h
    simpa [map_mul] using h
  · change ρ (e (e.symm b * a)) (e a)
    rw [map_mul, e.apply_symm_apply]
    exact hb (e a)

private theorem RightCon.comapEquiv_isMRegular_of_isMRegular {A : Type*} {B : Type*}
    [NonUnitalSemiring A] [NonUnitalSemiring B] (e : A ≃+* B) (ρ : RightCon B)
    (hρ : ρ.IsMRegular) : (RightCon.comapEquiv e ρ).IsMRegular := by
  rw [RightCon.isMRegular_def, RightIdeal.isMaximalSaturated_def] at hρ ⊢
  rcases hρ with ⟨hreg, _, hne_top, hmax⟩
  refine ⟨(RightCon.comapEquiv_isRegular e ρ).mpr hreg,
    RightIdeal.zeroIdeal_isSaturated _, ?_, ?_⟩
  · intro htop
    apply hne_top
    ext b
    refine ⟨fun _ ↦ RightIdeal.mem_top b, fun _ ↦ ?_⟩
    have hb : e.symm b ∈ RightIdeal.zeroIdeal (RightCon.comapEquiv e ρ) := by
      rw [htop]; exact RightIdeal.mem_top _
    rw [RightIdeal.mem_zeroIdeal_iff] at hb ⊢
    change ρ (e (e.symm b)) (e 0) at hb
    simpa using hb
  · intro I hIsat hle
    let J : RightIdeal B :=
      { carrier := {b : B | e.symm b ∈ I}
        zero_mem' := by change e.symm 0 ∈ I; rw [map_zero]; exact I.zero_mem
        add_mem' := fun {b₁ b₂} h₁ h₂ ↦ by
          change e.symm (b₁ + b₂) ∈ I; rw [map_add]; exact I.add_mem h₁ h₂
        mul_mem_right' := fun {b} c hb ↦ by
          change e.symm (b * c) ∈ I; rw [map_mul]; exact I.mul_mem_right (e.symm c) hb }
    have hJsat : J.IsSaturated ρ := by
      rw [RightIdeal.isSaturated_def] at hIsat ⊢
      intro b j hbj hj
      apply hIsat _ hj
      change ρ (e (e.symm b)) (e (e.symm j))
      simpa using hbj
    have hJle : RightIdeal.zeroIdeal ρ ≤ J := by
      intro b hb
      rw [RightIdeal.mem_zeroIdeal_iff] at hb
      apply hle
      rw [RightIdeal.mem_zeroIdeal_iff]
      change ρ (e (e.symm b)) (e 0)
      simpa using hb
    rcases hmax J hJsat hJle with hJ0 | hJtop
    · left; ext a
      refine ⟨fun ha ↦ ?_, fun ha ↦ hle ha⟩
      have hea : e a ∈ RightIdeal.zeroIdeal ρ := by
        rw [← hJ0]; change e.symm (e a) ∈ I; simpa using ha
      rw [RightIdeal.mem_zeroIdeal_iff] at hea ⊢
      change ρ (e a) (e 0)
      simpa using hea
    · right; ext a
      refine ⟨fun _ ↦ RightIdeal.mem_top a, fun _ ↦ ?_⟩
      have hea : e a ∈ J := by rw [hJtop]; exact RightIdeal.mem_top (e a)
      change e.symm (e a) ∈ I at hea
      simpa using hea

private theorem RightCon.comapEquiv_isMRegular {A : Type*} {B : Type*} [NonUnitalSemiring A]
    [NonUnitalSemiring B] (e : A ≃+* B) (ρ : RightCon B) :
    (RightCon.comapEquiv e ρ).IsMRegular ↔ ρ.IsMRegular :=
  ⟨fun h1 ↦ by
     have h2 := RightCon.comapEquiv_isMRegular_of_isMRegular e.symm (RightCon.comapEquiv e ρ) h1
     have heq : RightCon.comapEquiv e.symm (RightCon.comapEquiv e ρ) = ρ :=
       RightCon.ext fun a b ↦ by simp
     rwa [heq] at h2,
   RightCon.comapEquiv_isMRegular_of_isMRegular e ρ⟩

private theorem prod_top_isMRegular_of_isMRegular {R : Type*} {S : Type*} [NonUnitalSemiring R]
    [NonUnitalSemiring S] {σ : RightCon R} (hσ : σ.IsMRegular) :
    (σ.prod (⊤ : RightCon S)).IsMRegular := by
  rw [RightCon.isMRegular_def, RightCon.isRegular_def, RightIdeal.isMaximalSaturated_def] at hσ ⊢
  rcases hσ with ⟨⟨e, he⟩, _, hne_top, hmax⟩
  refine ⟨⟨(e, 0), fun p ↦ ⟨he p.1, trivial⟩⟩, RightIdeal.zeroIdeal_isSaturated _, ?_, ?_⟩
  · intro htop
    apply hne_top
    ext r
    refine ⟨fun _ ↦ RightIdeal.mem_top r, fun _ ↦ ?_⟩
    have hr : (r, (0 : S)) ∈ RightIdeal.zeroIdeal (σ.prod (⊤ : RightCon S)) := by
      rw [htop]; exact RightIdeal.mem_top (r, 0)
    rw [RightIdeal.mem_zeroIdeal_iff, RightCon.prod_apply] at hr
    rw [RightIdeal.mem_zeroIdeal_iff]
    exact hr.1
  · intro J hJsat hle
    by_cases hJ : J = RightIdeal.zeroIdeal (σ.prod (⊤ : RightCon S))
    · exact Or.inl hJ
    · right
      let I : RightIdeal R :=
        { carrier := {r : R | (r, (0 : S)) ∈ J}
          zero_mem' := J.zero_mem
          add_mem' := fun {a b} ha hb ↦ by simpa using J.add_mem ha hb
          mul_mem_right' := fun {a} r ha ↦ by simpa using J.mul_mem_right (r, 0) ha }
      have hIsat : I.IsSaturated σ := by
        rw [RightIdeal.isSaturated_def] at hJsat ⊢
        intro r i hri hi; exact hJsat ⟨hri, trivial⟩ hi
      have hIle : RightIdeal.zeroIdeal σ ≤ I := fun r hr ↦ by
        rw [RightIdeal.mem_zeroIdeal_iff] at hr
        apply hle; rw [RightIdeal.mem_zeroIdeal_iff, RightCon.prod_apply]
        exact ⟨hr, trivial⟩
      rcases hmax I hIsat hIle with hI0 | hItop
      · exfalso; apply hJ
        refine RightIdeal.ext fun p ↦ ⟨fun hp ↦ ?_, fun hp ↦ hle hp⟩
        rw [RightIdeal.isSaturated_def] at hJsat
        have hp0 : (p.1, (0 : S)) ∈ J := hJsat ⟨σ.refl p.1, trivial⟩ hp
        have hp1 : p.1 ∈ RightIdeal.zeroIdeal σ := by rw [← hI0]; exact hp0
        rw [RightIdeal.mem_zeroIdeal_iff] at hp1
        rw [RightIdeal.mem_zeroIdeal_iff, RightCon.prod_apply]
        exact ⟨hp1, trivial⟩
      · ext p
        refine ⟨fun _ ↦ RightIdeal.mem_top p, fun _ ↦ ?_⟩
        have hp1 : (p.1, (0 : S)) ∈ J := by change p.1 ∈ I; rw [hItop]; exact RightIdeal.mem_top p.1
        have hp2 : ((0 : R), p.2) ∈ J := by
          apply hle; rw [RightIdeal.mem_zeroIdeal_iff, RightCon.prod_apply]
          exact ⟨σ.refl 0, trivial⟩
        have hsum : (p.1, (0 : S)) + ((0 : R), p.2) = p := by ext <;> simp
        rw [← hsum]; exact J.add_mem hp1 hp2

private theorem top_prod_isMRegular_of_isMRegular {R : Type*} {S : Type*} [NonUnitalSemiring R]
    [NonUnitalSemiring S] {δ : RightCon S} (hδ : δ.IsMRegular) :
    ((⊤ : RightCon R).prod δ).IsMRegular := by
  have h1 := prod_top_isMRegular_of_isMRegular (S := R) hδ
  have heq : RightCon.comapEquiv (prodSwapEquiv R S) (δ.prod (⊤ : RightCon R)) =
      (⊤ : RightCon R).prod δ :=
    RightCon.ext fun p q ↦ by simp [prodSwapEquiv]
  rw [← heq]
  exact (RightCon.comapEquiv_isMRegular (prodSwapEquiv R S) _).mpr h1

private theorem zeroIdeal_eq_top_of_fst_snd_zero {R : Type*} {S : Type*} [NonUnitalSemiring R]
    [NonUnitalSemiring S] {ρ : RightCon (R × S)} (hreg : ρ.IsRegular)
    (h1 : ∀ a : R, RightCon.fst ρ a 0) (h2 : ∀ b : S, RightCon.snd ρ b 0) :
    RightIdeal.zeroIdeal ρ = ⊤ := by
  rw [RightCon.isRegular_def] at hreg
  rcases hreg with ⟨e, he⟩
  rcases h1 e.1 with ⟨s₁, s₂, hs₁₂⟩
  rcases h2 e.2 with ⟨r₁, r₂, hr₁₂⟩
  ext p
  refine ⟨fun _ ↦ RightIdeal.mem_top p, fun _ ↦ ?_⟩
  rw [RightIdeal.mem_zeroIdeal_iff]
  have he1 : ρ (e.1 * p.1, 0) (p.1, 0) := by
    have h := he (p.1, 0); rw [Prod.mul_def, mul_zero] at h; exact h
  have hp1 : ρ (p.1, (0 : S)) (0, 0) := by
    have hmul := ρ.mul_right (p.1, 0) hs₁₂
    simp only [Prod.mk_mul_mk, mul_zero, zero_mul] at hmul
    exact ρ.trans (ρ.symm he1) hmul
  have he2 : ρ (0, e.2 * p.2) (0, p.2) := by
    have h := he (0, p.2); rw [Prod.mul_def, mul_zero] at h; exact h
  have hp2 : ρ ((0 : R), p.2) (0, 0) := by
    have hmul := ρ.mul_right (0, p.2) hr₁₂
    simp only [Prod.mk_mul_mk, mul_zero, zero_mul] at hmul
    exact ρ.trans (ρ.symm he2) hmul
  have hsum : (p.1, (0 : S)) + ((0 : R), p.2) = p := by ext <;> simp
  have hsum0 : ((0 : R), (0 : S)) + ((0 : R), (0 : S)) = 0 := by ext <;> simp
  have hadd := ρ.add hp1 hp2
  rwa [hsum, hsum0] at hadd

private theorem prod_isMRegular_fst_branch {R : Type*} {S : Type*} [NonUnitalSemiring R]
    [NonUnitalSemiring S] {ρ : RightCon (R × S)} (hρ : ρ.IsMRegular)
    (hσ_top : RightIdeal.zeroIdeal (RightCon.fst ρ) ≠ ⊤) :
    ∃ σ : RightCon R, σ.IsMRegular ∧ ρ = σ.prod ⊤ := by
  have hρ_copy := hρ
  rw [RightCon.isMRegular_def, RightIdeal.isMaximalSaturated_def] at hρ_copy
  rcases hρ_copy with ⟨hreg, _, hne_top, hmax⟩
  let σ := RightCon.fst ρ
  let δ := RightCon.snd ρ
  let I₀ : RightIdeal (R × S) :=
    { carrier := {p : R × S | p.1 ∈ RightIdeal.zeroIdeal σ ∧ p.2 ∈ RightIdeal.zeroIdeal δ}
      zero_mem' := ⟨(RightIdeal.zeroIdeal σ).zero_mem, (RightIdeal.zeroIdeal δ).zero_mem⟩
      add_mem' := fun ha hb ↦
        ⟨(RightIdeal.zeroIdeal σ).add_mem ha.1 hb.1, (RightIdeal.zeroIdeal δ).add_mem ha.2 hb.2⟩
      mul_mem_right' := fun c ha ↦
        ⟨(RightIdeal.zeroIdeal σ).mul_mem_right c.1 ha.1,
         (RightIdeal.zeroIdeal δ).mul_mem_right c.2 ha.2⟩ }
  have hI₀_sat : I₀.IsSaturated ρ := by
    rw [RightIdeal.isSaturated_def]
    intro q p hqp hp
    have hrel := RightCon.le_fst_prod_snd ρ hqp
    rw [RightCon.prod_apply] at hrel
    refine ⟨?_, ?_⟩
    · rw [RightIdeal.mem_zeroIdeal_iff]
      exact σ.trans hrel.1 ((RightIdeal.mem_zeroIdeal_iff σ).mp hp.1)
    · rw [RightIdeal.mem_zeroIdeal_iff]
      exact δ.trans hrel.2 ((RightIdeal.mem_zeroIdeal_iff δ).mp hp.2)
  have hI₀_le : RightIdeal.zeroIdeal ρ ≤ I₀ := by
    intro p hp
    rw [RightIdeal.mem_zeroIdeal_iff] at hp
    have hrel := RightCon.le_fst_prod_snd ρ hp
    rw [RightCon.prod_apply] at hrel
    exact ⟨(RightIdeal.mem_zeroIdeal_iff σ).mpr hrel.1,
      (RightIdeal.mem_zeroIdeal_iff δ).mpr hrel.2⟩
  have hI₀_ne_top : I₀ ≠ ⊤ := by
    intro hI₀_top
    apply hne_top
    refine zeroIdeal_eq_top_of_fst_snd_zero hreg (fun a ↦ ?_) (fun b ↦ ?_)
    · have hm : (a, (0 : S)) ∈ I₀ := by rw [hI₀_top]; exact RightIdeal.mem_top _
      exact (RightIdeal.mem_zeroIdeal_iff σ).mp hm.1
    · have hm : ((0 : R), b) ∈ I₀ := by rw [hI₀_top]; exact RightIdeal.mem_top _
      exact (RightIdeal.mem_zeroIdeal_iff δ).mp hm.2
  have hI₀_eq : I₀ = RightIdeal.zeroIdeal ρ :=
    (hmax I₀ hI₀_sat hI₀_le).resolve_right hI₀_ne_top
  have hσ_mreg : σ.IsMRegular := by
    rw [RightCon.isMRegular_def, RightIdeal.isMaximalSaturated_def]
    refine ⟨RightCon.fst_isRegular hreg, RightIdeal.zeroIdeal_isSaturated σ, hσ_top, ?_⟩
    intro I hIsat hle
    let J : RightIdeal (R × S) :=
      { carrier := {p : R × S | p.1 ∈ I}
        zero_mem' := I.zero_mem
        add_mem' := fun ha hb ↦ I.add_mem ha hb
        mul_mem_right' := fun c ha ↦ I.mul_mem_right c.1 ha }
    have hJsat : J.IsSaturated ρ := by
      rw [RightIdeal.isSaturated_def] at hIsat ⊢
      intro q p hqp hp; exact hIsat (RightCon.le_fst_prod_snd ρ hqp).1 hp
    have hJle : RightIdeal.zeroIdeal ρ ≤ J := fun p hp ↦ hle (hI₀_le hp).1
    rcases hmax J hJsat hJle with hJ0 | hJtop
    · left; ext r
      refine ⟨fun hr ↦ ?_, fun hr ↦ hle hr⟩
      have hr0 : (r, (0 : S)) ∈ RightIdeal.zeroIdeal ρ := by rw [← hJ0]; exact hr
      exact (hI₀_le hr0).1
    · right; ext r
      refine ⟨fun _ ↦ RightIdeal.mem_top r, fun _ ↦ ?_⟩
      have hr0 : (r, (0 : S)) ∈ J := by rw [hJtop]; exact RightIdeal.mem_top (r, 0)
      exact hr0
  have hδ_top : RightIdeal.zeroIdeal δ = ⊤ := by
    let J : RightIdeal (R × S) :=
      { carrier := {p : R × S | p.1 ∈ RightIdeal.zeroIdeal σ}
        zero_mem' := (RightIdeal.zeroIdeal σ).zero_mem
        add_mem' := fun ha hb ↦ (RightIdeal.zeroIdeal σ).add_mem ha hb
        mul_mem_right' := fun c ha ↦ (RightIdeal.zeroIdeal σ).mul_mem_right c.1 ha }
    have hJsat : J.IsSaturated ρ := by
      rw [RightIdeal.isSaturated_def]
      intro q p hqp hp
      have hp1 : σ p.1 0 := (RightIdeal.mem_zeroIdeal_iff σ).mp hp
      exact (RightIdeal.mem_zeroIdeal_iff σ).mpr
        (σ.trans (RightCon.le_fst_prod_snd ρ hqp).1 hp1)
    have hJle : RightIdeal.zeroIdeal ρ ≤ J := fun p hp ↦ (hI₀_le hp).1
    have hJ_ne_top : J ≠ ⊤ := by
      intro hJtop; apply hσ_top; ext r
      refine ⟨fun _ ↦ RightIdeal.mem_top r, fun _ ↦ ?_⟩
      have hr0 : (r, (0 : S)) ∈ J := by rw [hJtop]; exact RightIdeal.mem_top (r, 0)
      exact hr0
    have hJ_eq : J = RightIdeal.zeroIdeal ρ :=
      (hmax J hJsat hJle).resolve_right hJ_ne_top
    ext s
    refine ⟨fun _ ↦ RightIdeal.mem_top s, fun _ ↦ ?_⟩
    have h0s : ((0 : R), s) ∈ J := (RightIdeal.zeroIdeal σ).zero_mem
    rw [hJ_eq] at h0s
    exact (hI₀_le h0s).2
  refine ⟨σ, hσ_mreg, RightCon.ext fun p q ↦ ?_⟩
  refine ⟨fun hpq ↦ ⟨(RightCon.le_fst_prod_snd ρ hpq).1, trivial⟩, fun ⟨hσpq, _⟩ ↦ ?_⟩
  have hcol : ∀ (r : R) (s : S), ρ (r, s) (r, 0) := fun r s ↦ by
    have hs0 : ((0 : R), s) ∈ I₀ :=
      ⟨(RightIdeal.zeroIdeal σ).zero_mem, by rw [hδ_top]; exact RightIdeal.mem_top s⟩
    rw [hI₀_eq, RightIdeal.mem_zeroIdeal_iff] at hs0
    simpa using ρ.add_right (r, 0) hs0
  rcases hσpq with ⟨s₁, s₂, hs₁₂⟩
  exact ρ.trans (hcol p.1 p.2)
    (ρ.trans (ρ.symm (hcol p.1 s₁)) (ρ.trans hs₁₂ (ρ.trans (hcol q.1 s₂) (ρ.symm (hcol q.1 q.2)))))

/-- A right congruence `ρ` on `R × S` is `m`-regular if and only if `ρ = σ × ∇_S` for some
`m`-regular `σ` on `R`, or `ρ = ∇_R × δ` for some `m`-regular `δ` on `S`. -/
theorem prod_isMRegular_iff {R : Type*} {S : Type*} [NonUnitalSemiring R] [NonUnitalSemiring S]
    (ρ : RightCon (R × S)) :
    ρ.IsMRegular ↔
      (∃ σ : RightCon R, σ.IsMRegular ∧ ρ = σ.prod ⊤) ∨
        (∃ δ : RightCon S, δ.IsMRegular ∧ ρ = (⊤ : RightCon R).prod δ) := by
  refine ⟨fun hρ ↦ ?_, ?_⟩
  · by_cases hσ_top : RightIdeal.zeroIdeal (RightCon.fst ρ) = ⊤
    · right
      let ρ' := RightCon.comapEquiv (prodSwapEquiv S R) ρ
      have hρ' : ρ'.IsMRegular :=
        (RightCon.comapEquiv_isMRegular (prodSwapEquiv S R) ρ).mpr hρ
      have hfst' : RightIdeal.zeroIdeal (RightCon.fst ρ') ≠ ⊤ := by
        intro htop
        have hρ_copy := hρ
        rw [RightCon.isMRegular_def, RightIdeal.isMaximalSaturated_def] at hρ_copy
        rcases hρ_copy with ⟨hreg, _, hne_top, _⟩
        apply hne_top
        refine zeroIdeal_eq_top_of_fst_snd_zero hreg (fun a ↦ ?_) (fun b ↦ ?_)
        · rw [← RightIdeal.mem_zeroIdeal_iff, hσ_top]; exact RightIdeal.mem_top a
        · have hb : RightCon.fst ρ' b 0 := by
            rw [← RightIdeal.mem_zeroIdeal_iff, htop]; exact RightIdeal.mem_top b
          rcases hb with ⟨r₁, r₂, hr₁₂⟩
          exact ⟨r₁, r₂, hr₁₂⟩
      rcases prod_isMRegular_fst_branch hρ' hfst' with ⟨δ, hδ, heq'⟩
      refine ⟨δ, hδ, RightCon.ext fun p q ↦ ?_⟩
      have h := RightCon.ext_iff.mp heq' (p.2, p.1) (q.2, q.1)
      simpa [ρ', prodSwapEquiv] using h
    · exact Or.inl (prod_isMRegular_fst_branch hρ hσ_top)
  · rintro (⟨σ, hσ, rfl⟩ | ⟨δ, hδ, rfl⟩)
    · exact prod_top_isMRegular_of_isMRegular hσ
    · exact top_prod_isMRegular_of_isMRegular hδ

private theorem prod_top_isSRegular_iff {R : Type*} {S : Type*} [NonUnitalSemiring R]
    [NonUnitalSemiring S] (σ : RightCon R) :
    (σ.prod (⊤ : RightCon S)).IsSRegular ↔ σ.IsSRegular := by
  refine ⟨fun hρ ↦ ?_, fun hσ ↦ ?_⟩
  · have hσm := ((prod_isMRegular_iff (σ.prod ⊤)).mp hρ.isMRegular).resolve_right (by
      rintro ⟨δ, hδ, heq⟩
      have hδ' := hδ
      rw [RightCon.isMRegular_def, RightIdeal.isMaximalSaturated_def] at hδ'
      apply hδ'.2.2.1; ext s
      refine ⟨fun _ ↦ RightIdeal.mem_top s, fun _ ↦ ?_⟩
      rw [RightIdeal.mem_zeroIdeal_iff]
      have h := (RightCon.ext_iff.mp heq (0, s) (0, 0)).mp ⟨σ.refl 0, trivial⟩
      exact h.2)
    rcases hσm with ⟨σ', hσ', heq⟩
    have hσσ' : σ = σ' := RightCon.ext fun r₁ r₂ ↦ by
      simpa using RightCon.ext_iff.mp heq (r₁, 0) (r₂, 0)
    subst hσσ'
    rw [RightCon.isSRegular_def, RightCon.isMaximalRegular_def] at hρ ⊢
    rw [RightCon.isMRegular_def] at hσ'
    refine ⟨⟨hσ'.1, ?_, ?_⟩, hσ'.2⟩
    · intro htop; apply hρ.1.2.1; ext p q; simp [htop]
    · intro φ hφ_reg hσ_le
      have hφ_prod_reg : (φ.prod (⊤ : RightCon S)).IsRegular := by
        rw [RightCon.isRegular_def] at hφ_reg ⊢
        rcases hφ_reg with ⟨e, he⟩
        exact ⟨(e, 0), fun p ↦ ⟨he p.1, trivial⟩⟩
      have hle : σ.prod (⊤ : RightCon S) ≤ φ.prod (⊤ : RightCon S) :=
        fun p q h ↦ ⟨hσ_le h.1, trivial⟩
      rcases hρ.1.2.2 (φ.prod ⊤) hφ_prod_reg hle with heq | htop
      · left; ext r₁ r₂; simpa using RightCon.ext_iff.mp heq (r₁, 0) (r₂, 0)
      · right; ext r₁ r₂; simpa using RightCon.ext_iff.mp htop (r₁, 0) (r₂, 0)
  · have hmreg := prod_top_isMRegular_of_isMRegular (S := S) hσ.isMRegular
    rw [RightCon.isMRegular_def] at hmreg
    rw [RightCon.isSRegular_def, RightCon.isMaximalRegular_def] at hσ ⊢
    refine ⟨⟨hmreg.1, ?_, ?_⟩, hmreg.2⟩
    · intro htop; apply hσ.1.2.1; ext r₁ r₂
      simpa using RightCon.ext_iff.mp htop (r₁, 0) (r₂, 0)
    · intro ψ hψ_reg hle
      have hσ_le_fst : σ ≤ RightCon.fst ψ := fun r₁ r₂ h ↦ ⟨0, 0, hle ⟨h, trivial⟩⟩
      rcases hσ.1.2.2 (RightCon.fst ψ) (RightCon.fst_isRegular hψ_reg) hσ_le_fst with heq | htop
      · left
        refine le_antisymm ?_ hle
        intro p q hpq
        have hfst : RightCon.fst ψ p.1 q.1 := (RightCon.le_fst_prod_snd ψ hpq).1
        rw [heq] at hfst
        exact ⟨hfst, trivial⟩
      · right; ext p q
        simp only [RightCon.top_apply, iff_true]
        have hfst : RightCon.fst ψ p.1 q.1 := by rw [htop]; exact RightCon.top_apply p.1 q.1
        rcases hfst with ⟨s₁, s₂, hs₁₂⟩
        have hcol : ∀ (r : R) (s : S), ψ (r, s) (r, 0) := fun r s ↦ hle ⟨σ.refl r, trivial⟩
        exact ψ.trans (hcol p.1 p.2)
          (ψ.trans (ψ.symm (hcol p.1 s₁))
            (ψ.trans hs₁₂ (ψ.trans (hcol q.1 s₂) (ψ.symm (hcol q.1 q.2)))))

private theorem RightCon.comapEquiv_isSRegular_of_isSRegular {A : Type*} {B : Type*}
    [NonUnitalSemiring A] [NonUnitalSemiring B] (e : A ≃+* B) (ρ : RightCon B)
    (hρ : ρ.IsSRegular) : (RightCon.comapEquiv e ρ).IsSRegular := by
  have hmreg := (RightCon.comapEquiv_isMRegular e ρ).mpr hρ.isMRegular
  rw [RightCon.isMRegular_def] at hmreg
  rw [RightCon.isSRegular_def, RightCon.isMaximalRegular_def] at hρ ⊢
  refine ⟨⟨hmreg.1, ?_, ?_⟩, hmreg.2⟩
  · intro htop; apply hρ.1.2.1; ext b₁ b₂
    simpa using RightCon.ext_iff.mp htop (e.symm b₁) (e.symm b₂)
  · intro φ hφ_reg hle
    let ψ := RightCon.comapEquiv e.symm φ
    have hψ_reg : ψ.IsRegular := (RightCon.comapEquiv_isRegular e.symm φ).mpr hφ_reg
    have hρ_le : ρ ≤ ψ := fun b₁ b₂ hb ↦ by
      change φ (e.symm b₁) (e.symm b₂)
      apply hle
      change ρ (e (e.symm b₁)) (e (e.symm b₂))
      simpa using hb
    rcases hρ.1.2.2 ψ hψ_reg hρ_le with heq | htop
    · left; ext a₁ a₂
      simpa [ψ] using RightCon.ext_iff.mp heq (e a₁) (e a₂)
    · right; ext a₁ a₂
      simpa [ψ] using RightCon.ext_iff.mp htop (e a₁) (e a₂)

private theorem RightCon.comapEquiv_isSRegular {A : Type*} {B : Type*} [NonUnitalSemiring A]
    [NonUnitalSemiring B] (e : A ≃+* B) (ρ : RightCon B) :
    (RightCon.comapEquiv e ρ).IsSRegular ↔ ρ.IsSRegular :=
  ⟨fun h1 ↦ by
     have h2 := RightCon.comapEquiv_isSRegular_of_isSRegular e.symm (RightCon.comapEquiv e ρ) h1
     have heq : RightCon.comapEquiv e.symm (RightCon.comapEquiv e ρ) = ρ :=
       RightCon.ext fun a b ↦ by simp
     rwa [heq] at h2,
   RightCon.comapEquiv_isSRegular_of_isSRegular e ρ⟩

private theorem top_prod_isSRegular_iff {R : Type*} {S : Type*} [NonUnitalSemiring R]
    [NonUnitalSemiring S] (δ : RightCon S) :
    ((⊤ : RightCon R).prod δ).IsSRegular ↔ δ.IsSRegular := by
  have heq : RightCon.comapEquiv (prodSwapEquiv R S) (δ.prod (⊤ : RightCon R)) =
      (⊤ : RightCon R).prod δ :=
    RightCon.ext fun p q ↦ by simp [prodSwapEquiv]
  rw [← heq, RightCon.comapEquiv_isSRegular, prod_top_isSRegular_iff]

/-- A right congruence `ρ` on `R × S` is `s`-regular if and only if `ρ = σ × ∇_S` for some
`s`-regular `σ` on `R`, or `ρ = ∇_R × δ` for some `s`-regular `δ` on `S`. -/
theorem prod_isSRegular_iff {R : Type*} {S : Type*} [NonUnitalSemiring R] [NonUnitalSemiring S]
    (ρ : RightCon (R × S)) :
    ρ.IsSRegular ↔
      (∃ σ : RightCon R, σ.IsSRegular ∧ ρ = σ.prod ⊤) ∨
        (∃ δ : RightCon S, δ.IsSRegular ∧ ρ = (⊤ : RightCon R).prod δ) := by
  refine ⟨fun hρ ↦ ?_, ?_⟩
  · rcases (prod_isMRegular_iff ρ).mp hρ.isMRegular with ⟨σ, _, rfl⟩ | ⟨δ, _, rfl⟩
    · exact Or.inl ⟨σ, (prod_top_isSRegular_iff σ).mp hρ, rfl⟩
    · exact Or.inr ⟨δ, (top_prod_isSRegular_iff δ).mp hρ, rfl⟩
  · rintro (⟨σ, hσ, rfl⟩ | ⟨δ, hδ, rfl⟩)
    · exact (prod_top_isSRegular_iff σ).mpr hσ
    · exact (top_prod_isSRegular_iff δ).mpr hδ

/-- Decomposition of the Jacobson `m`-radical over direct products:
`rad_m(R × S) = rad_m(R) × rad_m(S)`. -/
theorem radM_prod (R : Type u) (S : Type u) [NonUnitalSemiring R] [NonUnitalSemiring S]
    (p q : R × S) :
    radM (R × S) p q ↔ radM R p.1 q.1 ∧ radM S p.2 q.2 := by
  rw [← ringConToRightCon_apply, radM_eq_iInf_mRegular (R × S)]
  rw [← ringConToRightCon_apply, radM_eq_iInf_mRegular R]
  rw [← ringConToRightCon_apply, radM_eq_iInf_mRegular S]
  simp only [RightCon.iInf_apply]
  refine ⟨fun h ↦ ⟨fun σ hσ ↦ (h (σ.prod ⊤) (prod_top_isMRegular_of_isMRegular hσ)).1,
    fun δ hδ ↦ (h ((⊤ : RightCon R).prod δ) (top_prod_isMRegular_of_isMRegular hδ)).2⟩,
    fun ⟨hR, hS⟩ ρ hρ ↦ ?_⟩
  rcases (prod_isMRegular_iff ρ).mp hρ with ⟨σ, hσ, rfl⟩ | ⟨δ, hδ, rfl⟩
  · exact ⟨hR σ hσ, trivial⟩
  · exact ⟨trivial, hS δ hδ⟩

/-- Decomposition of the Jacobson `s`-radical over direct products:
`rad_s(R × S) = rad_s(R) × rad_s(S)`. -/
theorem radS_prod (R : Type u) (S : Type u) [NonUnitalSemiring R] [NonUnitalSemiring S]
    (p q : R × S) :
    radS (R × S) p q ↔ radS R p.1 q.1 ∧ radS S p.2 q.2 := by
  rw [← ringConToRightCon_apply, radS_eq_iInf_sRegular (R × S)]
  rw [← ringConToRightCon_apply, radS_eq_iInf_sRegular R]
  rw [← ringConToRightCon_apply, radS_eq_iInf_sRegular S]
  simp only [RightCon.iInf_apply]
  refine ⟨fun h ↦ ⟨fun σ hσ ↦ (h (σ.prod ⊤) ((prod_top_isSRegular_iff σ).mpr hσ)).1,
    fun δ hδ ↦ (h ((⊤ : RightCon R).prod δ) ((top_prod_isSRegular_iff δ).mpr hδ)).2⟩,
    fun ⟨hR, hS⟩ ρ hρ ↦ ?_⟩
  rcases (prod_isSRegular_iff ρ).mp hρ with ⟨σ, hσ, rfl⟩ | ⟨δ, hδ, rfl⟩
  · exact ⟨hR σ hσ, trivial⟩
  · exact ⟨trivial, hS δ hδ⟩

end ProductSemirings

end

end Papers.arxiv_2306_16417
