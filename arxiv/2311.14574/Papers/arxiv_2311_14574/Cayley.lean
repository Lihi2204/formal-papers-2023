module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Bonatto, "Two Galois connections for
   left quasigroups", arXiv:2311.14574, https://arxiv.org/abs/2311.14574. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_14574.Admissible
public import Mathlib.Algebra.Ring.Basic

import Mathlib.Tactic.Abel

/-!
# The Cayley Kernel, Faithfulness, Sharpness, and Structural Classes

Formalization of Section 1.3 (Cayley kernel, faithfulness, sharpness, homomorphic stability,
Lemma `\ref{sharp}`, Lemma `\ref{lemma O=con}`), together with the structural properties of
Mal'cev, superconnected idempotent, and semiregular idempotent left quasigroups, and the
canonical projection and affine wrappers `ProjTwo` and `AffineLQ` (`arXiv:2311.14574`,
`Galois_3.tex:243, 327-471, 683, 752-755, 1098-1100`).

## Main declarations

- `cayleyKernel`, `IsCayley`, `IsFaithful`: Cayley kernel $\lambda_Q = \mathrm{con}_1$, Cayley
  left quasigroups, and faithful left quasigroups.
- `le_cayleyKernel_iff_disRel_eq_bot`, `cayleyKernel_quot_eq`: Remark `\ref{remark on lambda}`.
- `quotCon_orbit_disUpper_le_cayleyKernel`, `quotCon_orbit_disRel_le_cayleyKernel`:
  Lemma `\ref{lemma below lambda}`.
- `IsSharp`, `IsSharp.quot`, `isSharp_of_surjective`, `isSharp_iff_orbit_disRel_and_disUpper`,
  `cayley_orbit_eq_cayleySetoid_tfae`: sharpness, Corollary `\ref{staB_under_H}`,
  Lemma `\ref{sharp}`, and Lemma `\ref{lemma O=con}`.
- `IsIdempotent.isConnectedBy_dis_of_isConnected`, `IsMaltsevLQ.isConnectedBy_dis`,
  `IsMaltsevLQ.isSharp`, `IsSuperconnected.isFaithful_of_isIdempotent`,
  `IsSuperconnected.all_quot_isFaithful_of_isIdempotent`,
  `IsSemiregular.isQuandle_of_isIdempotent`: direct proofs of the cited structural properties.
- `ProjTwo`, `AffineLQ`: canonical wrapper carriers for the 2-element projection quandle
  $\mathcal{P}_2$ and affine left quasigroups $\mathrm{Aff}(A, g, f, c)$.

## Source correspondence

- `Galois_3.tex:243` (`[Maltsev_paper, Prop 3.6]`): `IsIdempotent.isConnectedBy_dis_of_isConnected`,
  `IsMaltsevLQ.isConnectedBy_dis`.
- `Galois_3.tex:345-356`: `cayleyKernel`, `IsCayley`,
  `le_cayleyKernel_iff_disRel_eq_bot`, `cayleyKernel_quot_eq`.
- `Galois_3.tex:374-376`: `quotCon_orbit_disUpper_le_cayleyKernel`,
  `quotCon_orbit_disRel_le_cayleyKernel`.
- `Galois_3.tex:401-425`: `IsSharp`, `IsSharp.quot`,
  `isSharp_of_surjective`, `isSharp_iff_orbit_disRel_and_disUpper`.
- `Galois_3.tex:429, 448-470`: `IsFaithful`,
  `cayley_orbit_eq_cayleySetoid_tfae`, `IsSharp.of_orbitCongruence_eq_cayleySetoid`,
  `all_quot_isFaithful_of_surjective`.
- `Galois_3.tex:683, 753-755`: `IsSemiregular.isQuandle_of_isIdempotent`,
  `IsMaltsevLQ.isSharp`, `IsSuperconnected.all_quot_isFaithful_of_isIdempotent`.
-/

public section

universe u

namespace Papers.arxiv_2311_14574

open FirstOrder FirstOrder.Language

/-! ### Cayley Kernel, Faithfulness, and Quotient Preservation -/

section CayleyKernel

/-- The Cayley kernel $\lambda_Q = \mathrm{con}_1$ relating $x, y \in Q$ iff $L_x = L_y$
(`Galois_3.tex:345-346`). -/
@[expose] def cayleyKernel (Q : Type*) [LeftQuasigroup Q] : Setoid Q :=
  cayleySetoid (⊥ : Subgroup (lmlt Q))

theorem cayleyKernel_def (Q : Type*) [LeftQuasigroup Q] :
    cayleyKernel Q = cayleySetoid (⊥ : Subgroup (lmlt Q)) := rfl

@[simp, grind =]
theorem cayleyKernel_rel {Q : Type*} [LeftQuasigroup Q] {x y : Q} :
    cayleyKernel Q x y ↔ LeftQuasigroup.leftMulPerm x = LeftQuasigroup.leftMulPerm y := by
  change leftMulGen x * (leftMulGen y)⁻¹ ∈ (⊥ : Subgroup (lmlt Q)) ↔ _
  rw [Subgroup.mem_bot, mul_inv_eq_one, Subtype.ext_iff, coe_leftMulGen, coe_leftMulGen]

theorem cayleyKernel_rel_iff_forall {Q : Type*} [LeftQuasigroup Q] {x y : Q} :
    cayleyKernel Q x y ↔ ∀ z : Q, x * z = y * z := by
  simp only [cayleyKernel_rel, Equiv.ext_iff, LeftQuasigroup.leftMulPerm_apply]

/-- A left quasigroup `Q` is Cayley if its Cayley kernel $\lambda_Q$ is a congruence
(`Galois_3.tex:347`). -/
@[expose] def IsCayley (Q : Type*) [LeftQuasigroup Q] : Prop :=
  ∃ α : Con Q, α.toSetoid = cayleyKernel Q

section
variable {Q : Type*} [LeftQuasigroup Q]

theorem isCayley_def : IsCayley Q = ∃ α : Con Q, α.toSetoid = cayleyKernel Q := rfl

theorem isCayley_iff :
    IsCayley Q ↔
      ∀ x₁ x₂ y₁ y₂ : Q, cayleyKernel Q x₁ x₂ → cayleyKernel Q y₁ y₂ →
        cayleyKernel Q (x₁ * y₁) (x₂ * y₂) ∧
          cayleyKernel Q (LeftQuasigroup.ldiv x₁ y₁) (LeftQuasigroup.ldiv x₂ y₂) := by
  refine ⟨?_, fun h ↦ ⟨Con.mk' (cayleyKernel Q) (fun hx hy ↦ (h _ _ _ _ hx hy).1)
    (fun hx hy ↦ (h _ _ _ _ hx hy).2), rfl⟩⟩
  rintro ⟨α, hα⟩ x₁ x₂ y₁ y₂ hx hy
  have hrel : ∀ u v : Q, α u v ↔ cayleyKernel Q u v := fun u v ↦ by
    change α.toSetoid u v ↔ _; rw [hα]
  exact ⟨(hrel _ _).mp (α.mul_equiv ((hrel _ _).mpr hx) ((hrel _ _).mpr hy)),
    (hrel _ _).mp (α.ldiv_equiv ((hrel _ _).mpr hx) ((hrel _ _).mpr hy))⟩

/-- Racks are Cayley left quasigroups (`Galois_3.tex:347`). -/
theorem IsRack.isCayley (hr : IsRack Q) : IsCayley Q := by
  rw [isCayley_iff]
  intro x₁ x₂ y₁ y₂ hx hy
  simp only [cayleyKernel_rel_iff_forall] at hx hy ⊢
  refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩
  · have h1 : (x₁ * y₁) * z = x₁ * (y₁ * LeftQuasigroup.ldiv x₁ z) := by
      have h := hr x₁ y₁ (LeftQuasigroup.ldiv x₁ z)
      rw [LeftQuasigroup.mul_ldiv_cancel] at h
      exact h.symm
    have h2 : (x₂ * y₂) * z = x₂ * (y₂ * LeftQuasigroup.ldiv x₂ z) := by
      have h := hr x₂ y₂ (LeftQuasigroup.ldiv x₂ z)
      rw [LeftQuasigroup.mul_ldiv_cancel] at h
      exact h.symm
    have hldiv : LeftQuasigroup.ldiv x₁ z = LeftQuasigroup.ldiv x₂ z := by
      apply (LeftQuasigroup.leftMulPerm x₁).injective
      rw [LeftQuasigroup.leftMulPerm_apply, LeftQuasigroup.mul_ldiv_cancel,
        LeftQuasigroup.leftMulPerm_apply, hx, LeftQuasigroup.mul_ldiv_cancel]
    rw [h1, h2, hldiv, hy, hx]
  · have h1 : x₁ * (LeftQuasigroup.ldiv x₁ y₁ * z) = y₁ * (x₁ * z) := by
      rw [hr x₁ (LeftQuasigroup.ldiv x₁ y₁) z, LeftQuasigroup.mul_ldiv_cancel]
    have h2 : x₂ * (LeftQuasigroup.ldiv x₂ y₂ * z) = y₂ * (x₂ * z) := by
      rw [hr x₂ (LeftQuasigroup.ldiv x₂ y₂) z, LeftQuasigroup.mul_ldiv_cancel]
    apply (LeftQuasigroup.leftMulPerm x₁).injective
    simp only [LeftQuasigroup.leftMulPerm_apply]
    rw [h1, hx (LeftQuasigroup.ldiv x₂ y₂ * z), h2, hx z, hy]

end

/-- A left quasigroup `Q` is faithful if $\lambda_Q = 0_Q$ (`Galois_3.tex:429`). -/
@[expose] def IsFaithful (Q : Type*) [LeftQuasigroup Q] : Prop :=
  cayleyKernel Q = ⊥

variable {Q : Type*} [LeftQuasigroup Q]

theorem isFaithful_def : IsFaithful Q = (cayleyKernel Q = ⊥) := rfl

@[simp, grind =]
theorem isFaithful_iff :
    IsFaithful Q ↔ ∀ x y : Q,
      LeftQuasigroup.leftMulPerm x = LeftQuasigroup.leftMulPerm y → x = y := by
  simp only [IsFaithful, Setoid.ext_iff, cayleyKernel_rel, Setoid.bot_def]
  exact ⟨fun h x y hxy ↦ (h x y).mp hxy, fun h x y ↦ ⟨h x y, fun hxy ↦ hxy ▸ rfl⟩⟩

theorem IsFaithful.isCayley (hf : IsFaithful Q) : IsCayley Q :=
  ⟨⊥, by rw [hf]; rfl⟩

/-- `[nilpotentleft, Remark 2.7]` (i):
`α ≤ λ_Q` iff `Dis_α = 1` (`Galois_3.tex:352`). -/
theorem le_cayleyKernel_iff_disRel_eq_bot (α : Con Q) :
    α.toSetoid ≤ cayleyKernel Q ↔ disRel α = ⊥ := by
  refine ⟨fun h ↦ (Subgroup.eq_bot_iff_forall _).mpr fun g hg ↦ ?_,
    fun h x y hxy ↦ ?_⟩
  · rw [disRel_def] at hg
    induction hg using Subgroup.closure_induction with
    | mem _ hm =>
      rcases hm with ⟨k, x, y, hxy, rfl⟩
      have heq : leftMulGen x = leftMulGen y := by
        rw [← mul_inv_eq_one]
        change cayleyKernel Q x y
        exact h hxy
      rw [heq]
      simp
    | one => rfl
    | mul _ _ _ _ iha ihb => rw [iha, ihb, mul_one]
    | inv _ _ iha => rw [iha, inv_one]
  · have hmem : leftMulGen x * (leftMulGen y)⁻¹ ∈ disRel α := leftMulGen_mul_inv_mem_disRel hxy
    rw [h] at hmem
    exact hmem

/-- `[nilpotentleft, Remark 2.7]` (ii):
`λ_{Q/α} = con_{Dis^α} / α` (`Galois_3.tex:354`). -/
theorem cayleyKernel_quot_eq (α : Con Q) :
    cayleyKernel (Quot α) = quotSetoid (le_cayleySetoid_disUpper α) := by
  ext q₁ q₂
  induction q₁ using quotInduction with | h x
  induction q₂ using quotInduction with | h y
  simp only [cayleyKernel_rel, quotSetoid_rel, cayleySetoid_rel]
  refine ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩
  · have heq : lmltMap α (leftMulGen x * (leftMulGen y)⁻¹) = 1 := by
      simp only [map_mul, map_inv, lmltMap_leftMulGen, mul_inv_eq_one, Subtype.ext_iff,
        coe_leftMulGen]
      exact hxy
    have hdis : disMap α ⟨leftMulGen x * (leftMulGen y)⁻¹,
        leftMulGen_mul_inv_mem_disRel trivial⟩ = 1 := Subtype.ext heq
    exact (disMap_eq_one_iff α).mp hdis
  · have hdis : disMap α ⟨leftMulGen x * (leftMulGen y)⁻¹,
        leftMulGen_mul_inv_mem_disRel trivial⟩ = 1 := (disMap_eq_one_iff α).mpr hxy
    have heq : lmltMap α (leftMulGen x * (leftMulGen y)⁻¹) = 1 := congrArg Subtype.val hdis
    simp only [map_mul, map_inv, lmltMap_leftMulGen, mul_inv_eq_one, Subtype.ext_iff,
      coe_leftMulGen] at heq
    exact heq

/-- `[nilpotentleft, Lemma 2.9]`, first part:
for `β = O_{Dis^α}`, `α / β ≤ λ_{Q / β}` (`Galois_3.tex:375`). -/
theorem quotCon_orbit_disUpper_le_cayleyKernel (α : Con Q) :
    (quotCon (orbitCongruence_disUpperCon_le α)).toSetoid ≤
      cayleyKernel (Quot (orbitCongruence (disUpperCon α))) := by
  rw [le_cayleyKernel_iff_disRel_eq_bot, prop_pi_disRel]
  rw [Subgroup.eq_bot_iff_forall]
  rintro _ ⟨g, hg, rfl⟩
  have hker : disRel α ≤ disUpper (orbitCongruence (disUpperCon α)).toSetoid := by
    refine le_trans (disRel_le_disUpper α) ?_
    change disUpperCon α ≤ disUpperCon (orbitCongruence (disUpperCon α))
    rw [disUpperCon_orbitCongruence_disUpperCon α]
  have h1 : disMap (orbitCongruence (disUpperCon α))
      ⟨g, disRel_le_dis α hg⟩ = 1 := (disMap_eq_one_iff _).mpr (hker hg)
  exact congrArg Subtype.val h1

/-- `[nilpotentleft, Lemma 2.9]`, second part:
for `γ = O_{Dis_α}`, `α / γ ≤ λ_{Q / γ}` (`Galois_3.tex:375`). -/
theorem quotCon_orbit_disRel_le_cayleyKernel (α : Con Q) :
    (quotCon (orbitCongruence_disRelCon_le α)).toSetoid ≤
      cayleyKernel (Quot (orbitCongruence (disRelCon α))) := by
  rw [le_cayleyKernel_iff_disRel_eq_bot, prop_pi_disRel]
  rw [Subgroup.eq_bot_iff_forall]
  rintro _ ⟨g, hg, rfl⟩
  have hker : disRel α ≤ disUpper (orbitCongruence (disRelCon α)).toSetoid :=
    admissible_le_disUpperCon_orbitCongruence (disRelCon α)
  have h1 : disMap (orbitCongruence (disRelCon α))
      ⟨g, disRel_le_dis α hg⟩ = 1 := (disMap_eq_one_iff _).mpr (hker hg)
  exact congrArg Subtype.val h1

end CayleyKernel

/-! ### Sharpness, `Cor \ref{staB_under_H}`, `Lem \ref{sharp}`, and `Lem \ref{lemma O=con}` -/

section Sharpness

/-- A left quasigroup `Q` is sharp if whenever `α ≤ β` in `Con Q` and `β / α ≤ λ_{Q/α}`,
one has `α = β` (`Galois_3.tex:401`). -/
@[expose] def IsSharp (Q : Type*) [LeftQuasigroup Q] : Prop :=
  ∀ α β : Con Q, (h : α ≤ β) → (quotCon h).toSetoid ≤ cayleyKernel (Quot α) → α = β

variable {Q : Type*} [LeftQuasigroup Q]

theorem isSharp_def :
    IsSharp Q =
      (∀ α β : Con Q, (h : α ≤ β) → (quotCon h).toSetoid ≤ cayleyKernel (Quot α) → α = β) :=
  rfl

/-- Canonical isomorphism `Quot (β.comap f) ≃* Quot β` for any surjective homomorphism `f`. -/
@[expose] noncomputable def quotComapEquiv {Q₁ Q₂ : Type*} [LeftQuasigroup Q₁] [LeftQuasigroup Q₂]
    (f : Q₁ →ₙ* Q₂) (hf : Function.Surjective f) (β : Con Q₂) :
    Quot (β.comap (mulHomToLang f)) ≃* Quot β :=
  MulEquiv.ofBijective
    (quotLift (β.comap (mulHomToLang f)) ((quotMk β).comp f)
      fun _ _ hxy ↦ quotMk_eq_iff.mpr hxy)
    ⟨fun q₁ q₂ hq ↦ by
      induction q₁ using quotInduction with | h x
      induction q₂ using quotInduction with | h y
      change quotMk β (f x) = quotMk β (f y) at hq
      exact (@quotMk_eq_iff _ _ (β.comap (mulHomToLang f)) x y).mpr
        ((@quotMk_eq_iff _ _ β (f x) (f y)).mp hq),
     fun q ↦ by
      induction q using quotInduction with | h y
      obtain ⟨x, rfl⟩ := hf y
      exact ⟨quotMk _ x, rfl⟩⟩

@[simp]
theorem quotComapEquiv_quotMk {Q₁ Q₂ : Type*} [LeftQuasigroup Q₁] [LeftQuasigroup Q₂]
    (f : Q₁ →ₙ* Q₂) (hf : Function.Surjective f) (β : Con Q₂) (x : Q₁) :
    quotComapEquiv f hf β (quotMk _ x) = quotMk β (f x) := rfl

theorem isSharp_iff_quot_le_cayleyKernel :
    IsSharp Q ↔ ∀ α : Con Q, ∀ η : Con (Quot α),
      η.toSetoid ≤ cayleyKernel (Quot α) → η = ⊥ := by
  refine ⟨fun h α η hη ↦ ?_, fun h α β hab hq ↦ ?_⟩
  · let hcomp := (conCorrespondence α).symm η
    have hαβ : α ≤ hcomp.1 := hcomp.2
    have hquot : quotCon hαβ = η := (conCorrespondence α).apply_symm_apply η
    have hle : (quotCon hαβ).toSetoid ≤ cayleyKernel (Quot α) := hquot ▸ hη
    have heq : α = hcomp.1 := h α hcomp.1 hαβ hle
    rw [← hquot]
    ext q₁ q₂
    induction q₁ using quotInduction with | h x
    induction q₂ using quotInduction with | h y
    simp only [quotCon_rel, Congruence.bot_rel, quotMk_eq_iff, ← heq]
  · have hbot := h α (quotCon hab) hq
    ext x y
    refine ⟨fun hx ↦ hab hx, fun hx ↦ ?_⟩
    have := (quotCon_rel hab x y).mpr hx
    rw [hbot, Congruence.bot_rel, quotMk_eq_iff] at this
    exact this

theorem isFaithful_of_mulEquiv {Q₁ Q₂ : Type*} [LeftQuasigroup Q₁] [LeftQuasigroup Q₂]
    (e : Q₁ ≃* Q₂) (hf : IsFaithful Q₁) : IsFaithful Q₂ := by
  rw [isFaithful_iff] at hf ⊢
  intro y₁ y₂ hy
  obtain ⟨x₁, rfl⟩ := e.surjective y₁
  obtain ⟨x₂, rfl⟩ := e.surjective y₂
  congr 1
  apply hf
  ext z
  simp only [LeftQuasigroup.leftMulPerm_apply]
  apply e.injective
  rw [e.map_mul, e.map_mul]
  exact congrArg (fun p : Equiv.Perm Q₂ ↦ p (e z)) hy

theorem isSharp_of_mulEquiv {Q₁ Q₂ : Type*} [LeftQuasigroup Q₁] [LeftQuasigroup Q₂]
    (e : Q₁ ≃* Q₂) (hs : IsSharp Q₁) : IsSharp Q₂ := by
  rw [isSharp_iff_quot_le_cayleyKernel] at hs ⊢
  intro α₂ η₂ hη₂
  let qEquiv := quotComapEquiv e.toMulHom e.surjective α₂
  let η₁ := η₂.comap (mulHomToLang qEquiv.toMulHom)
  have hη₁ : η₁.toSetoid ≤ cayleyKernel (Quot (α₂.comap (mulHomToLang e.toMulHom))) := by
    intro u₁ u₂ hu
    rw [cayleyKernel_rel_iff_forall]
    intro v
    apply qEquiv.injective
    rw [qEquiv.map_mul, qEquiv.map_mul]
    have hu' : η₂ (qEquiv u₁) (qEquiv u₂) := hu
    exact cayleyKernel_rel_iff_forall.mp (hη₂ hu') (qEquiv v)
  have hbot : η₁ = ⊥ := hs _ η₁ hη₁
  ext q₁ q₂
  have hq := congrArg (fun c : Con _ ↦ c (qEquiv.symm q₁) (qEquiv.symm q₂)) hbot
  simpa [η₁, Congruence.bot_rel, qEquiv.symm_apply_eq] using hq

/-- Closure of `IsSharp` under quotients (`Galois_3.tex:404-407`). -/
theorem IsSharp.quot (h : IsSharp Q) (α : Con Q) : IsSharp (Quot α) := by
  rw [isSharp_iff_quot_le_cayleyKernel] at h ⊢
  intro β η hη
  let α' := (conCorrespondence α).symm β
  have he : β = quotCon α'.2 := ((conCorrespondence α).apply_symm_apply β).symm
  let f : Quot α'.1 →ₙ* Quot β :=
    quotLift α'.1 ((quotMk β).comp (quotMk α)) fun _ _ hxy ↦ by
      simp only [Con.ker_rel, MulHom.comp_apply, quotMk_eq_iff, he, quotCon_rel]
      exact hxy
  have hf_surj : Function.Surjective f := fun q ↦ by
    induction q using quotInduction with | h q₀
    induction q₀ using quotInduction with | h x
    exact ⟨quotMk α'.1 x, rfl⟩
  have hf_inj : Function.Injective f := fun q₁ q₂ hq ↦ by
    induction q₁ using quotInduction with | h x
    induction q₂ using quotInduction with | h y
    simp only [f, quotLift_apply, MulHom.comp_apply, quotMk_eq_iff, he, quotCon_rel] at hq
    exact quotMk_eq_iff.mpr hq
  let iso : Quot α'.1 ≃* Quot β := MulEquiv.ofBijective f ⟨hf_inj, hf_surj⟩
  let η₁ : Con (Quot α'.1) := η.comap (mulHomToLang iso.toMulHom)
  have hη₁ : η₁.toSetoid ≤ cayleyKernel (Quot α'.1) := by
    intro u₁ u₂ hu
    rw [cayleyKernel_rel_iff_forall]
    intro v
    apply iso.injective
    rw [iso.map_mul, iso.map_mul]
    exact cayleyKernel_rel_iff_forall.mp (hη hu) (iso v)
  have hbot : η₁ = ⊥ := h α'.1 η₁ hη₁
  ext q₁ q₂
  have hq := congrArg (fun c : Con (Quot α'.1) ↦ c (iso.symm q₁) (iso.symm q₂)) hbot
  simpa [η₁, Congruence.bot_rel, iso.symm_apply_eq] using hq

/-- `Corollary \ref{staB_under_H}`: the class of sharp left quasigroups is closed under
homomorphic images (`Galois_3.tex:404-407`). -/
theorem isSharp_of_surjective {Q' : Type*} [LeftQuasigroup Q'] (f : Q →ₙ* Q')
    (hf : Function.Surjective f) (hs : IsSharp Q) : IsSharp Q' :=
  isSharp_of_mulEquiv (quotKerEquivOfSurjective f hf) (hs.quot (Con.ker f))

/-- `Lemma \ref{sharp}`: $Q$ is sharp iff $\mathcal{O}_{\mathrm{Dis}_\alpha} =
\mathcal{O}_{\mathrm{Dis}^\alpha} = \alpha$ for every $\alpha \in \mathrm{Con}(Q)$
(`Galois_3.tex:411-417`). -/
theorem isSharp_iff_orbit_disRel_and_disUpper :
    IsSharp Q ↔
      ∀ α : Con Q,
        orbitCongruence (disRelCon α) = α ∧ orbitCongruence (disUpperCon α) = α := by
  refine ⟨fun h α ↦ ?_, fun h α β hαβ hle ↦ ?_⟩
  · have hsub1 : orbitCongruence (disRelCon α) = α :=
      h _ α (orbitCongruence_disRelCon_le α) (quotCon_orbit_disRel_le_cayleyKernel α)
    have hsub2 : orbitCongruence (disUpperCon α) = α :=
      h _ α (orbitCongruence_disUpperCon_le α) (quotCon_orbit_disUpper_le_cayleyKernel α)
    exact ⟨hsub1, hsub2⟩
  · have hdis : disRel β ≤ disUpper α.toSetoid := by
      have hb : disRel (quotCon hαβ) = ⊥ := (le_cayleyKernel_iff_disRel_eq_bot _).mp hle
      rw [prop_pi_disRel] at hb
      intro g hg
      have himg : lmltMap α g ∈ (disRel β).map (lmltMap α) := ⟨g, hg, rfl⟩
      rw [hb, Subgroup.mem_bot] at himg
      have hdis1 : disMap α ⟨g, disRel_le_dis β hg⟩ = 1 := Subtype.ext himg
      exact (disMap_eq_one_iff α).mp hdis1
    have hle1 : β ≤ α := by
      calc β = orbitCongruence (disRelCon β) := (h β).1.symm
        _ ≤ orbitCongruence (disUpperCon α) := orbitCongruence_mono hdis
        _ = α := (h α).2
    exact le_antisymm hαβ hle1

/-- If `Q` is sharp, then `orbitCongruence : Admissible Q → Con Q` is surjective
(`Galois_3.tex:427`). -/
theorem IsSharp.surjective_orbitCongruence (h : IsSharp Q) :
    Function.Surjective (orbitCongruence (Q := Q)) := fun α ↦
  ⟨disUpperCon α, (isSharp_iff_orbit_disRel_and_disUpper.mp h α).2⟩

/-- If `Q` is sharp, then `disUpperCon : Con Q → Admissible Q` is injective
(`Galois_3.tex:427`). -/
theorem IsSharp.injective_disUpperCon (h : IsSharp Q) :
    Function.Injective (disUpperCon (Q := Q)) := fun α β hab ↦ by
  have heq := congrArg orbitCongruence hab
  rwa [(isSharp_iff_orbit_disRel_and_disUpper.mp h α).2,
    (isSharp_iff_orbit_disRel_and_disUpper.mp h β).2] at heq

/-- If `Q` is sharp, then `disRelCon : Con Q → Admissible Q` is injective
(`Galois_3.tex:427`). -/
theorem IsSharp.injective_disRelCon (h : IsSharp Q) :
    Function.Injective (disRelCon (Q := Q)) := fun α β hab ↦ by
  have heq := congrArg orbitCongruence hab
  rwa [(isSharp_iff_orbit_disRel_and_disUpper.mp h α).1,
    (isSharp_iff_orbit_disRel_and_disUpper.mp h β).1] at heq

end Sharpness

/-- `Lemma \ref{lemma O=con}`: TFAE for a left quasigroup $Q$:
(i) $\mathcal{O}_N = \mathrm{con}_N$ for all $N \in \mathcal{N}'(Q)$;
(ii) $\mathcal{O}_{\mathrm{Dis}_\alpha} = \mathcal{O}_{\mathrm{Dis}^\alpha} = \alpha =
\mathrm{con}_{\mathrm{Dis}_\alpha} = \mathrm{con}_{\mathrm{Dis}^\alpha}$ for all $\alpha$;
(iii) $Q/\alpha$ is faithful for every $\alpha \in \mathrm{Con}(Q)$ (`Galois_3.tex:448-468`). -/
theorem cayley_orbit_eq_cayleySetoid_tfae (Q : Type*) [LeftQuasigroup Q] :
    List.TFAE
      [∀ N : Admissible Q, (orbitCongruence N).toSetoid = cayleySetoid N.toSubgroup,
       ∀ α : Con Q,
         (orbitCongruence (disRelCon α)).toSetoid = α.toSetoid ∧
         (orbitCongruence (disUpperCon α)).toSetoid = α.toSetoid ∧
         α.toSetoid = cayleySetoid (disRel α) ∧
         α.toSetoid = cayleySetoid (disUpper α.toSetoid),
       ∀ α : Con Q, IsFaithful (Quot α)] := by
  tfae_have 1 → 2 := fun h α ↦ by
    have h1 := orbitCongruence_disRelCon_le_disUpperCon α
    have h2 := orbitCongruence_disUpperCon_le α
    have h3 := le_cayleySetoid_disRel α
    have h4 := cayleySetoid_disRel_le_disUpper α
    have eq1 : (orbitCongruence (disRelCon α)).toSetoid = cayleySetoid (disRel α) :=
      h (disRelCon α)
    have eq2 : (orbitCongruence (disUpperCon α)).toSetoid = cayleySetoid (disUpper α.toSetoid) :=
      h (disUpperCon α)
    have ha : (orbitCongruence (disRelCon α)).toSetoid = α.toSetoid :=
      le_antisymm (le_trans h1 h2) (le_trans h3 (le_of_eq eq1.symm))
    have hb : (orbitCongruence (disUpperCon α)).toSetoid = α.toSetoid :=
      le_antisymm h2 (le_trans h3 (le_trans h4 (le_of_eq eq2.symm)))
    have hc : α.toSetoid = cayleySetoid (disRel α) :=
      le_antisymm h3 (le_trans (le_of_eq eq1.symm) (le_trans h1 h2))
    have hd : α.toSetoid = cayleySetoid (disUpper α.toSetoid) :=
      le_antisymm (le_trans h3 h4) (le_trans (le_of_eq eq2.symm) h2)
    exact ⟨ha, hb, hc, hd⟩
  tfae_have 2 → 3 := fun h α ↦ by
    rw [IsFaithful, cayleyKernel_quot_eq]
    ext q₁ q₂
    induction q₁ using quotInduction with | h x
    induction q₂ using quotInduction with | h y
    simp only [quotSetoid_rel, Setoid.bot_def, quotMk_eq_iff]
    have hd := (h α).2.2.2
    have hiff : cayleySetoid (disUpper α.toSetoid) x y ↔ α x y := by
      change cayleySetoid (disUpper α.toSetoid) x y ↔ α.toSetoid x y
      rw [← hd]
    exact hiff
  tfae_have 3 → 1 := fun h N ↦ by
    let α := orbitCongruence N
    have hf : IsFaithful (Quot α) := h α
    rw [IsFaithful, cayleyKernel_quot_eq] at hf
    have hc_disUpper : cayleySetoid (disUpper α.toSetoid) = α.toSetoid := by
      ext x y
      have hq := Setoid.ext_iff.mp hf (quotMk α x) (quotMk α y)
      simp only [quotSetoid_rel, Setoid.bot_def, quotMk_eq_iff] at hq
      exact hq
    refine le_antisymm N.orbit_le_cayley ?_
    calc cayleySetoid N.toSubgroup
        ≤ cayleySetoid (disUpper α.toSetoid) :=
          cayleySetoid_mono (admissible_le_disUpperCon_orbitCongruence N)
      _ = α.toSetoid := hc_disUpper
  tfae_finish

section SharpnessCorollaries
variable {Q : Type*} [LeftQuasigroup Q]

/-- In particular, if $\mathcal{O}_* = \mathrm{con}_*$ on $\mathcal{N}'(Q)$, then $Q$ is sharp
(`Lemma \ref{lemma O=con}`, `Galois_3.tex:456`). -/
theorem IsSharp.of_orbitCongruence_eq_cayleySetoid
    (h : ∀ N : Admissible Q, (orbitCongruence N).toSetoid = cayleySetoid N.toSubgroup) :
    IsSharp Q := by
  rw [isSharp_iff_orbit_disRel_and_disUpper]
  have h2 := ((cayley_orbit_eq_cayleySetoid_tfae Q).out 1 2).mp h
  intro α
  exact ⟨Congruence.ext fun x y ↦ Setoid.ext_iff.mp (h2 α).1 x y,
    Congruence.ext fun x y ↦ Setoid.ext_iff.mp (h2 α).2.1 x y⟩

/-- The property that every quotient is faithful is closed under homomorphic images
(`Galois_3.tex:470`). -/
theorem all_quot_isFaithful_of_surjective {Q' : Type*} [LeftQuasigroup Q']
    (f : Q →ₙ* Q') (hf : Function.Surjective f) (h : ∀ α : Con Q, IsFaithful (Quot α)) :
    ∀ β : Con Q', IsFaithful (Quot β) := fun β ↦
  isFaithful_of_mulEquiv (quotComapEquiv f hf β) (h (β.comap (mulHomToLang f)))

end SharpnessCorollaries

/-! ### Structural Theorems: Mal'cev, Superconnected, and Semiregular Left Quasigroups -/

section StructuralClasses
variable {Q : Type*} [LeftQuasigroup Q]

/-- `[Maltsev_paper, Proposition 3.6]` (idempotent case): every connected idempotent left
quasigroup is connected by its displacement group (`Galois_3.tex:243`). -/
theorem IsIdempotent.isConnectedBy_dis_of_isConnected (hid : Quasigroup.IsIdempotent Q)
    (hc : IsConnected Q) : IsConnectedBy Q (dis Q) := by
  rw [isConnected_iff] at hc
  rw [isConnectedBy_iff]
  intro x y
  obtain ⟨g, rfl⟩ := hc x y
  obtain ⟨d, hd, k, rfl⟩ := lmlt_eq_dis_mul_zpowers y g
  have hfix : (leftMulGen y ^ k).1 y = y := by
    have hz : ∀ n : ℕ, (leftMulGen y ^ n).1 y = y := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        have hstep : (leftMulGen y ^ (n + 1)).1 y = y * (leftMulGen y ^ n).1 y := by
          rw [pow_succ']
          rfl
        rw [hstep, ih, hid y]
    cases k with
    | ofNat n => simpa using hz n
    | negSucc n =>
      have hinv : (leftMulGen y ^ Int.negSucc n).1 = ((leftMulGen y ^ (n + 1))⁻¹).1 := by
        rw [Int.negSucc_eq, ← Nat.cast_succ, zpow_neg, zpow_natCast]
      rw [hinv]
      apply (leftMulGen y ^ (n + 1)).1.injective
      change ((leftMulGen y ^ (n + 1)) * (leftMulGen y ^ (n + 1))⁻¹).1 y =
        (leftMulGen y ^ (n + 1)).1 y
      rw [mul_inv_cancel, hz (n + 1)]
      rfl
  exact ⟨d, hd, by change d.1 ((leftMulGen y ^ k).1 y) = d.1 y; rw [hfix]⟩

private lemma term_realize_const_lmlt {Q' : Type*} [LeftQuasigroup Q']
    (hcay : ∀ a b : Q', LeftQuasigroup.leftMulPerm a = LeftQuasigroup.leftMulPerm b)
    (q₀ : Q') {n : ℕ} (t : leftQuasigroupLanguage.Term (Fin n)) :
    ∃ (i : Fin n) (k : ℤ), ∀ v : Fin n → Q',
      t.realize v = ((LeftQuasigroup.leftMulPerm q₀) ^ k) (v i) := by
  induction t with
  | var j => exact ⟨j, 0, fun _ ↦ rfl⟩
  | func op ts ih =>
    cases op with
    | mul =>
      obtain ⟨i, k, hk⟩ := ih 1
      refine ⟨i, k + 1, fun v ↦ ?_⟩
      change (ts 0).realize v * (ts 1).realize v = _
      have heq : LeftQuasigroup.leftMulPerm ((ts 0).realize v) =
          LeftQuasigroup.leftMulPerm q₀ := hcay _ q₀
      have hact := DFunLike.congr_fun heq ((ts 1).realize v)
      simp only [LeftQuasigroup.leftMulPerm_apply] at hact
      rw [hact, hk v, add_comm k 1, zpow_add, zpow_one]
      rfl
    | ldiv =>
      obtain ⟨i, k, hk⟩ := ih 1
      refine ⟨i, k - 1, fun v ↦ ?_⟩
      change LeftQuasigroup.ldiv ((ts 0).realize v) ((ts 1).realize v) = _
      have heq : (LeftQuasigroup.leftMulPerm ((ts 0).realize v))⁻¹ =
          (LeftQuasigroup.leftMulPerm q₀)⁻¹ := congrArg Inv.inv (hcay _ q₀)
      have hact := DFunLike.congr_fun heq ((ts 1).realize v)
      change LeftQuasigroup.ldiv ((ts 0).realize v) ((ts 1).realize v) =
        LeftQuasigroup.ldiv q₀ ((ts 1).realize v) at hact
      rw [hact, hk v, sub_eq_neg_add, zpow_add, zpow_neg_one]
      rfl

theorem IsMaltsevLQ.of_surjective {Q' : Type*} [LeftQuasigroup Q']
    (f : Q →ₙ* Q') (hf : Function.Surjective f) (hm : IsMaltsevLQ Q) : IsMaltsevLQ Q' :=
  let ⟨m, hm⟩ := hm
  ⟨m, IsMaltsevTermOn.of_surjective (φ := mulHomToLang f) hf hm⟩

theorem IsMaltsevLQ.quot (hm : IsMaltsevLQ Q) (α : Con Q) : IsMaltsevLQ (Quot α) :=
  hm.of_surjective (quotMk α) (quotMk_surjective α)

/-- `[Maltsev_paper, Proposition 3.6]` (Mal'cev case): every Mal'cev left quasigroup is
connected by its displacement group (`Galois_3.tex:243`). -/
theorem IsMaltsevLQ.isConnectedBy_dis (hm : IsMaltsevLQ Q) : IsConnectedBy Q (dis Q) := by
  let α := orbitCongruence (⊤ : Admissible Q)
  have hmQ : IsMaltsevLQ (Quot α) := hm.quot α
  obtain ⟨m, hmQ⟩ := hmQ
  rw [isConnectedBy_iff]
  intro x y
  by_cases hne : Nonempty (Quot α)
  · obtain ⟨q₀⟩ := hne
    have hconst : ∀ a b : Quot α,
        LeftQuasigroup.leftMulPerm a = LeftQuasigroup.leftMulPerm b := by
      intro a b
      induction a using quotInduction with | h u
      induction b using quotInduction with | h v
      have hmem : leftMulGen u * (leftMulGen v)⁻¹ ∈ (⊤ : Admissible Q) :=
        leftMulGen_mul_inv_mem_disRel trivial
      have hdis : (disMap α ⟨leftMulGen u * (leftMulGen v)⁻¹,
          leftMulGen_mul_inv_mem_disRel trivial⟩) = 1 := by
        rw [disMap_eq_one_iff]
        refine ⟨leftMulGen_mul_inv_mem_disRel trivial, fun z ↦ ⟨_, hmem, rfl⟩⟩
      have heq : lmltMap α (leftMulGen u * (leftMulGen v)⁻¹) = 1 := congrArg Subtype.val hdis
      simp only [map_mul, map_inv, lmltMap_leftMulGen, mul_inv_eq_one, Subtype.ext_iff,
        coe_leftMulGen] at heq
      exact heq
    obtain ⟨i, k, hk⟩ := term_realize_const_lmlt hconst q₀ m
    have hsub : Subsingleton (Quot α) := ⟨fun a b ↦ by
      have h1 := (hmQ a b).1
      have h2 := (hmQ a b).2
      have h3 := (hk ![a, a, a]).symm.trans (hmQ a a).1
      rw [hk] at h1
      rw [hk] at h2
      fin_cases i
      · exact h2.symm.trans h1
      · change ((LeftQuasigroup.leftMulPerm q₀) ^ k) a = b at h1
        change ((LeftQuasigroup.leftMulPerm q₀) ^ k) a = a at h3
        exact h3.symm.trans h1
      · change ((LeftQuasigroup.leftMulPerm q₀) ^ k) b = a at h2
        have h4 := (hk ![b, b, b]).symm.trans (hmQ b b).1
        change ((LeftQuasigroup.leftMulPerm q₀) ^ k) b = b at h4
        exact h2.symm.trans h4⟩
    have hxy : quotMk α x = quotMk α y := Subsingleton.elim _ _
    exact (orbitCongruence_rel (⊤ : Admissible Q)).mp (quotMk_eq_iff.mp hxy)
  · exact False.elim (hne ⟨quotMk α y⟩)

private lemma term_lmlt_congr_cayley {Q' : Type*} [LeftQuasigroup Q']
    {η : Con Q'} (hη : η.toSetoid ≤ cayleyKernel Q') {n : ℕ}
    (t : leftQuasigroupLanguage.Term (Fin n)) :
    ∃ (i : Fin n) (g : (Fin n → Q') → lmlt Q'),
      (∀ v : Fin n → Q', t.realize v = (g v).1 (v i)) ∧
      (∀ v₁ v₂ : Fin n → Q', (∀ j, η (v₁ j) (v₂ j)) → g v₁ = g v₂) := by
  induction t with
  | var j => exact ⟨j, fun _ ↦ 1, fun _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  | func op ts ih =>
    cases op with
    | mul =>
      obtain ⟨i, g, hg, hcongr⟩ := ih 1
      refine ⟨i, fun v ↦ leftMulGen ((ts 0).realize v) * g v, fun v ↦ ?_, fun v₁ v₂ hv ↦ ?_⟩
      · change (ts 0).realize v * (ts 1).realize v = _
        rw [hg v]; rfl
      · have h0 : η ((ts 0).realize v₁) ((ts 0).realize v₂) := η.realize_term_equiv (ts 0) hv
        have hperm : leftMulGen ((ts 0).realize v₁) = leftMulGen ((ts 0).realize v₂) := by
          ext z
          exact DFunLike.congr_fun (cayleyKernel_rel.mp (hη h0)) z
        dsimp only
        rw [hperm, hcongr v₁ v₂ hv]
    | ldiv =>
      obtain ⟨i, g, hg, hcongr⟩ := ih 1
      refine ⟨i, fun v ↦ (leftMulGen ((ts 0).realize v))⁻¹ * g v, fun v ↦ ?_, fun v₁ v₂ hv ↦ ?_⟩
      · change LeftQuasigroup.ldiv ((ts 0).realize v) ((ts 1).realize v) = _
        rw [hg v]; rfl
      · have h0 : η ((ts 0).realize v₁) ((ts 0).realize v₂) := η.realize_term_equiv (ts 0) hv
        have hperm : leftMulGen ((ts 0).realize v₁) = leftMulGen ((ts 0).realize v₂) := by
          ext z
          exact DFunLike.congr_fun (cayleyKernel_rel.mp (hη h0)) z
        dsimp only
        rw [hperm, hcongr v₁ v₂ hv]

/-- Mal'cev left quasigroups are sharp (`Galois_3.tex:753`, omitting strongly abelian
congruences). -/
theorem IsMaltsevLQ.isSharp (hm : IsMaltsevLQ Q) : IsSharp Q := by
  rw [isSharp_iff_quot_le_cayleyKernel]
  intro α η hη
  obtain ⟨m, hmQ⟩ := hm.quot α
  obtain ⟨i, g, hg, hcongr⟩ := term_lmlt_congr_cayley hη m
  ext x y
  rw [Congruence.bot_rel]
  refine ⟨fun hxy ↦ ?_, fun hxy ↦ hxy ▸ η.refl x⟩
  have heqv : ∀ v₁ v₂ : Fin 3 → Quot α, (∀ j, v₁ j = x ∨ v₁ j = y) →
      (∀ j, v₂ j = x ∨ v₂ j = y) → ∀ j, η (v₁ j) (v₂ j) := by
    intro v₁ v₂ h1 h2 j
    rcases h1 j with h1j | h1j <;> rcases h2 j with h2j | h2j <;> rw [h1j, h2j]
    · exact η.refl _
    · exact hxy
    · exact η.symm hxy
    · exact η.refl _
  have g01 : g ![x, x, y] = g ![x, x, x] :=
    hcongr _ _ (heqv _ _ (by intro j; fin_cases j <;> simp) (by intro j; fin_cases j <;> simp))
  have g02 : g ![x, y, y] = g ![x, x, x] :=
    hcongr _ _ (heqv _ _ (by intro j; fin_cases j <;> simp) (by intro j; fin_cases j <;> simp))
  have g03 : g ![y, y, y] = g ![x, x, x] :=
    hcongr _ _ (heqv _ _ (by intro j; fin_cases j <;> simp) (by intro j; fin_cases j <;> simp))
  have h1 := (hmQ x y).1
  have h2 := (hmQ x y).2
  have h3 := (hmQ x x).1
  have h4 := (hmQ y y).1
  rw [hg, g01] at h1
  rw [hg, g02] at h2
  rw [hg] at h3
  rw [hg, g03] at h4
  fin_cases i
  · exact h2.symm.trans h1
  · exact h3.symm.trans h1
  · exact h2.symm.trans h4

/-- Superconnected idempotent left quasigroups are faithful (`[Super]`, `Galois_3.tex:754`). -/
theorem IsSuperconnected.isFaithful_of_isIdempotent (hs : IsSuperconnected Q)
    (hid : Quasigroup.IsIdempotent Q) : IsFaithful Q := by
  rw [isFaithful_iff]
  intro x y hxy
  have hmul_eq : ∀ z : Q, x * z = y * z := fun z ↦
    DFunLike.congr_fun hxy z
  have hldiv_eq : ∀ z : Q, LeftQuasigroup.ldiv x z = LeftQuasigroup.ldiv y z := fun z ↦
    DFunLike.congr_fun (congrArg Inv.inv hxy) z
  let S : Subalgebra Q :=
    { carrier := {x, y}
      mul_mem' := by
        rintro a b (ha | ha) (hb | hb)
        · rw [ha, hb, hid x]; exact Or.inl rfl
        · rw [ha, Set.mem_singleton_iff.mp hb, hmul_eq y, hid y]; exact Or.inr rfl
        · rw [Set.mem_singleton_iff.mp ha, hb, ← hmul_eq x, hid x]; exact Or.inl rfl
        · rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb, hid y]; exact Or.inr rfl
      ldiv_mem' := by
        have hldiv_self : ∀ z : Q, LeftQuasigroup.ldiv z z = z := fun z ↦
          (congrArg (LeftQuasigroup.ldiv z) (hid z)).symm.trans
            (LeftQuasigroup.ldiv_mul_cancel z z)
        rintro a b (ha | ha) (hb | hb)
        · rw [ha, hb, hldiv_self x]; exact Or.inl rfl
        · rw [ha, Set.mem_singleton_iff.mp hb, hldiv_eq y, hldiv_self y]; exact Or.inr rfl
        · rw [Set.mem_singleton_iff.mp ha, hb, ← hldiv_eq x, hldiv_self x]; exact Or.inl rfl
        · rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb, hldiv_self y]
          exact Or.inr rfl }
  have hc : IsConnected S := hs S
  rw [isConnected_iff] at hc
  obtain ⟨h, hh⟩ := hc ⟨x, Or.inl rfl⟩ ⟨y, Or.inr rfl⟩
  have htriv : ∀ g : lmlt S, g = 1 := by
    intro g
    induction g using lmlt_induction with
    | hgen a =>
      ext b
      have ha := a.2
      have hb := b.2
      change a.1 * b.1 = b.1
      rcases ha with (ha : a.1 = x) | (ha : a.1 = y) <;>
        rcases hb with (hb : b.1 = x) | (hb : b.1 = y) <;> rw [ha, hb]
      · exact hid x
      · rw [hmul_eq y, hid y]
      · rw [← hmul_eq x, hid x]
      · exact hid y
    | hone => rfl
    | hmul a b iha ihb => rw [iha, ihb, mul_one]
    | hinv a iha => rw [iha, inv_one]
  rw [htriv h] at hh
  exact congrArg Subtype.val hh

/-- Superconnectedness descends along surjective homomorphisms. -/
theorem IsSuperconnected.of_surjective {Q' : Type*} [LeftQuasigroup Q'] (f : Q →ₙ* Q')
    (hf : Function.Surjective f) (hs : IsSuperconnected Q) : IsSuperconnected Q' := by
  intro S'
  let S := S'.comap f
  let fS : S →ₙ* S' :=
    { toFun := fun x ↦ ⟨f x.1, x.2⟩
      map_mul' := fun a b ↦ Subtype.ext (f.map_mul a.1 b.1) }
  have hsurj : Function.Surjective fS := fun ⟨y, hy⟩ ↦
    let ⟨x, hx⟩ := hf y
    ⟨⟨x, by simpa [S, hx] using hy⟩, Subtype.ext hx⟩
  exact isConnected_of_surjective fS hsurj (hs S)

/-- Idempotence descends along surjective homomorphisms. -/
theorem isIdempotent_of_surjective {Q' : Type*} [LeftQuasigroup Q'] (f : Q →ₙ* Q')
    (hf : Function.Surjective f) (hid : Quasigroup.IsIdempotent Q) :
    Quasigroup.IsIdempotent Q' := by
  rw [Quasigroup.isIdempotent_iff] at hid ⊢
  intro y
  obtain ⟨x, rfl⟩ := hf y
  rw [← f.map_mul, hid x]

/-- Every quotient of a superconnected idempotent left quasigroup is faithful
(`Galois_3.tex:754`). -/
theorem IsSuperconnected.all_quot_isFaithful_of_isIdempotent (hs : IsSuperconnected Q)
    (hid : Quasigroup.IsIdempotent Q) (α : Con Q) : IsFaithful (Quot α) :=
  (hs.of_surjective (quotMk α) (quotMk_surjective α)).isFaithful_of_isIdempotent
    (isIdempotent_of_surjective (quotMk α) (quotMk_surjective α) hid)

/-- Superconnected idempotent left quasigroups are sharp (`Galois_3.tex:754`). -/
theorem IsSuperconnected.isSharp_of_isIdempotent (hs : IsSuperconnected Q)
    (hid : Quasigroup.IsIdempotent Q) : IsSharp Q :=
  IsSharp.of_orbitCongruence_eq_cayleySetoid
    (((cayley_orbit_eq_cayleySetoid_tfae Q).out 3 1).mp
      (hs.all_quot_isFaithful_of_isIdempotent hid))

/-- `[nilpotentleft, Lemma 3.3]`: every semiregular idempotent left quasigroup is a quandle
(`Galois_3.tex:683`). -/
theorem IsSemiregular.isQuandle_of_isIdempotent (hreg : IsSemiregular Q)
    (hid : Quasigroup.IsIdempotent Q) : IsQuandle Q := by
  refine ⟨fun x y z ↦ ?_, hid⟩
  let u : lmlt Q :=
    (leftMulGen x * leftMulGen y)⁻¹ * (leftMulGen (x * y) * leftMulGen x)
  have hu : u ∈ dis Q := by
    rw [mem_dis_iff_exists_prod_zpow]
    refine ⟨4, ![y, x, x * y, x], ![-1, -1, 1, 1], by decide, ?_⟩
    simp only [List.ofFn_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ,
      List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, zpow_neg, zpow_one]
    simp only [u, mul_inv_rev, mul_assoc]
  have hfix : (⟨u, hu⟩ : dis Q).1.1 y = y := by
    change ((leftMulGen x * leftMulGen y)⁻¹).1 ((x * y) * (x * y)) = y
    rw [hid (x * y), mul_inv_rev]
    change LeftQuasigroup.ldiv y (LeftQuasigroup.ldiv x (x * y)) = y
    rw [LeftQuasigroup.ldiv_mul_cancel]
    have hy : LeftQuasigroup.ldiv y (y * y) = y := LeftQuasigroup.ldiv_mul_cancel y y
    rwa [hid y] at hy
  have h1 : (⟨u, hu⟩ : dis Q) = 1 :=
    Subtype.ext (isSemiregular_iff.mp hreg y u hu hfix)
  have heq : leftMulGen x * leftMulGen y = leftMulGen (x * y) * leftMulGen x := by
    have := congrArg Subtype.val h1
    rw [Subgroup.coe_one, inv_mul_eq_one] at this
    exact this
  exact DFunLike.congr_fun (congrArg Subtype.val heq) z

end StructuralClasses

/-! ### Canonical Projection and Affine Left Quasigroup Carriers -/

section CanonicalModels

/-- The 2-element projection quandle $\mathcal{P}_2$ with `x * y = y` (`Galois_3.tex:199, 560`). -/
@[ext]
structure ProjTwo : Type where
  /-- Underlying element of `Fin 2`. -/
  val : Fin 2
  deriving DecidableEq, Fintype, Inhabited

namespace ProjTwo

instance instLeftQuasigroup : LeftQuasigroup ProjTwo where
  mul _ y := y
  ldiv _ y := y
  mul_ldiv_cancel _ _ := rfl
  ldiv_mul_cancel _ _ := rfl

@[simp]
theorem mul_def (x y : ProjTwo) : x * y = y := rfl

@[simp]
theorem ldiv_def (x y : ProjTwo) : LeftQuasigroup.ldiv x y = y := rfl

theorem nontrivial : Nontrivial ProjTwo :=
  ⟨⟨⟨0⟩, ⟨1⟩, by decide⟩⟩

theorem isIdempotent : Quasigroup.IsIdempotent ProjTwo := fun _ ↦ rfl

theorem isQuandle : IsQuandle ProjTwo := ⟨fun _ _ _ ↦ rfl, isIdempotent⟩

theorem dis_eq_bot : dis ProjTwo = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  ext y
  have hl : ∀ a : ProjTwo, leftMulGen a = 1 := fun a ↦ by ext z; rfl
  have hdis := mem_dis_iff_exists_prod_zpow.mp hg
  rcases hdis with ⟨n, x, k, _, rfl⟩
  simp [hl]

theorem cayleyKernel_eq_top : cayleyKernel ProjTwo = ⊤ := by
  ext x y
  rw [cayleyKernel_rel_iff_forall]
  simp only [mul_def, implies_true, true_iff]
  trivial

theorem isSimple : IsSimple ProjTwo := by
  refine ⟨nontrivial, fun α ↦ ?_⟩
  by_cases h : α ⟨0⟩ ⟨1⟩
  · right
    ext x y
    rcases x with ⟨x⟩; rcases y with ⟨y⟩
    fin_cases x <;> fin_cases y <;> simp only [Congruence.top_rel, iff_true]
    · exact α.refl _
    · exact h
    · exact α.symm h
    · exact α.refl _
  · left
    ext x y
    rcases x with ⟨x⟩; rcases y with ⟨y⟩
    fin_cases x <;> fin_cases y <;>
      simp only [Congruence.bot_rel, mk.injEq, Fin.mk.injEq]
    · exact ⟨fun _ ↦ trivial, fun _ ↦ α.refl _⟩
    · exact ⟨fun h01 ↦ (h h01).elim, fun h01 ↦ by cases h01⟩
    · exact ⟨fun h10 ↦ (h (α.symm h10)).elim, fun h10 ↦ by cases h10⟩
    · exact ⟨fun _ ↦ trivial, fun _ ↦ α.refl _⟩

end ProjTwo

/-- Affine left quasigroup $\mathrm{Aff}(A, g, f, c)$ over an abelian group `A` with
$g \in \mathrm{End}(A)$, $f \in \mathrm{Aut}(A)$, $c \in A$, and $a \cdot b = g(a) + f(b) + c$
(`Galois_3.tex:1098-1100`). -/
@[ext]
structure AffineLQ (A : Type u) [AddCommGroup A] (g : AddMonoid.End A) (f : A ≃+ A)
    (c : A) : Type u where
  /-- Underlying element of the abelian group `A`. -/
  val : A
  deriving DecidableEq

namespace AffineLQ
section Basic
variable {A : Type u} [AddCommGroup A] {g : AddMonoid.End A} {f : A ≃+ A} {c : A}

instance instFintype [Fintype A] : Fintype (AffineLQ A g f c) :=
  Fintype.ofEquiv A ⟨mk, val, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instInhabited : Inhabited (AffineLQ A g f c) := ⟨⟨0⟩⟩

instance instNontrivial [Nontrivial A] : Nontrivial (AffineLQ A g f c) :=
  let ⟨a, b, hab⟩ := exists_pair_ne A
  ⟨⟨⟨a⟩, ⟨b⟩, fun h ↦ hab (congrArg val h)⟩⟩

instance instLeftQuasigroup : LeftQuasigroup (AffineLQ A g f c) where
  mul a b := ⟨g a.val + f b.val + c⟩
  ldiv a b := ⟨f.symm (b.val - g a.val - c)⟩
  mul_ldiv_cancel a b := by
    ext
    change g a.val + f (f.symm (b.val - g a.val - c)) + c = b.val
    rw [AddEquiv.apply_symm_apply]
    abel
  ldiv_mul_cancel a b := by
    ext
    change f.symm ((g a.val + f b.val + c) - g a.val - c) = b.val
    have heq : g a.val + f b.val + c - g a.val - c = f b.val := by abel
    rw [heq, AddEquiv.symm_apply_apply]

@[simp, grind =]
theorem val_mul (a b : AffineLQ A g f c) :
    (a * b).val = g a.val + f b.val + c := rfl

@[simp, grind =]
theorem val_ldiv (a b : AffineLQ A g f c) :
    (LeftQuasigroup.ldiv a b).val = f.symm (b.val - g a.val - c) := rfl

theorem isIdempotent_iff :
    Quasigroup.IsIdempotent (AffineLQ A g f c) ↔
      c = 0 ∧ ∀ a : A, g a + f a = a := by
  refine ⟨fun h ↦ ?_, fun ⟨hc, hgf⟩ a ↦ ?_⟩
  · have h0 := congrArg val (h ⟨0⟩)
    simp only [val_mul, map_zero, add_zero, zero_add] at h0
    refine ⟨h0, fun a ↦ ?_⟩
    have ha := congrArg val (h ⟨a⟩)
    simpa only [val_mul, h0, add_zero] using ha
  · ext
    simp [hc, hgf a.val]

/-- Endomorphism $1 - f \in \mathrm{End}(A)$ associated to an automorphism
$f \in \mathrm{Aut}(A)$. -/
@[expose] def oneSubEnd (f : A ≃+ A) : AddMonoid.End A where
  toFun x := x - f x
  map_zero' := by simp
  map_add' x y := by simp; abel

@[simp, grind =]
theorem oneSubEnd_apply (f : A ≃+ A) (x : A) : oneSubEnd f x = x - f x := rfl

theorem isRack_of_eq_sub (h : ∀ a : A, g a = a - f a) :
    IsRack (AffineLQ A g f 0) := by
  intro x y z
  ext
  simp only [val_mul, h, add_zero, map_add, map_sub]
  abel

theorem isQuandle_of_eq_sub (h : ∀ a : A, g a = a - f a) :
    IsQuandle (AffineLQ A g f 0) :=
  ⟨isRack_of_eq_sub h, isIdempotent_iff.mpr ⟨rfl, fun a ↦ by simp [h]⟩⟩

theorem isRack_of_one_sub :
    IsRack (AffineLQ A (oneSubEnd f) f 0) :=
  isRack_of_eq_sub (fun _ ↦ rfl)

theorem isQuandle_of_one_sub :
    IsQuandle (AffineLQ A (oneSubEnd f) f 0) :=
  isQuandle_of_eq_sub (fun _ ↦ rfl)

end Basic
end AffineLQ

end CanonicalModels

end Papers.arxiv_2311_14574
