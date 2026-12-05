module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahem Yakzan Hasan, Rudra Narayan Padhan,
   "Finite-dimensional nilpotent Lie superalgebras of class two and skew-supersymmetric bilinear
   maps", arXiv:2303.15088, https://arxiv.org/abs/2303.15088. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2303.15088/README.md.
-/

public import Papers.arxiv_2303_15088.CategoryEquivalence
public import Papers.arxiv_2303_15088.EpicenterCharacterization
public import Papers.arxiv_2303_15088.GaneaSequence
public import Papers.arxiv_2303_15088.SuperExteriorMultiplier

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Schur Multiplier, Epicenter, and Capability via $\mathcal{SSKE}$

Formalization of the abelian Schur multiplier identification (Equation `\ref{eq21}`, line 298),
Schur multiplier and epicenter correspondences between $\mathcal{SN}_2$ and $\mathcal{SSKE}$
(Proposition, lines 682–685; Proposition `\label{pro45}`, lines 707–710), capability criterion
(Corollary, lines 727–729), and quotient epicenter monotonicity (Corollary, lines 782–785) in
`arXiv:2303.15088` (Hasan and Padhan).
-/

public section
namespace Papers.arxiv_2303_15088
open Superalgebra TensorProduct
open LieSuperalgebra hiding Module Subalgebra Equiv
universe u
private lemma map_units_smul {F M N : Type*} [Field F] [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] (f : M →ₗ[F] N) (u : ℤˣ) (x : M) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp
private lemma bracket_self_even {F L : Type*} [Field F] [NeZero (2 : F)] [AddCommGroup L]
    [Module F L] {ℒ : ZMod 2 → Submodule F L} [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]
    {x : L} (hx : x ∈ ℒ 0) : bracket ℒ x x = 0 := by
  have h2 : (2 : F) • bracket ℒ x x = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr (by simpa using bracket_skew hx hx)
  exact (smul_eq_zero.mp h2).resolve_left (NeZero.ne (2 : F))
/-! ### Section 1: Abelian Schur Multiplier and Graded Exterior Square -/
section LocalExt
private def localExtRel (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (𝒱 : ZMod 2 → Submodule F V) : Submodule F (V ⊗[F] V) :=
  Submodule.span F ({t | ∃ (i j : ZMod 2) (a b : V), a ∈ 𝒱 i ∧ b ∈ 𝒱 j ∧
    t = a ⊗ₜ[F] b + koszulSign i j • (b ⊗ₜ[F] a)} ∪ {t | ∃ a : V, a ∈ 𝒱 0 ∧ t = a ⊗ₜ[F] a})
private abbrev LocalExtSq (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (𝒱 : ZMod 2 → Submodule F V) : Type _ := (V ⊗[F] V) ⧸ localExtRel F 𝒱
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
private def localWedge (𝒱 : ZMod 2 → Submodule F V) : V →ₗ[F] V →ₗ[F] LocalExtSq F 𝒱 :=
  LinearMap.mk₂ F (fun u v ↦ (localExtRel F 𝒱).mkQ (u ⊗ₜ[F] v))
    (fun _ _ _ ↦ by rw [TensorProduct.add_tmul, map_add])
    (fun _ _ _ ↦ by rw [← TensorProduct.smul_tmul', map_smul])
    (fun _ _ _ ↦ by rw [TensorProduct.tmul_add, map_add])
    (fun _ _ _ ↦ by rw [TensorProduct.tmul_smul, map_smul])
private lemma localWedge_skew (𝒱 : ZMod 2 → Submodule F V) {i j : ZMod 2} {a b : V}
    (ha : a ∈ 𝒱 i) (hb : b ∈ 𝒱 j) : localWedge 𝒱 a b = -(koszulSign i j • localWedge 𝒱 b a) :=
  eq_neg_of_add_eq_zero_left <| by
    change (localExtRel F 𝒱).mkQ (a ⊗ₜ[F] b) +
      koszulSign i j • (localExtRel F 𝒱).mkQ (b ⊗ₜ[F] a) = 0
    rw [← map_units_smul, ← map_add]
    exact (Submodule.Quotient.mk_eq_zero _).mpr <|
      Submodule.subset_span (Or.inl ⟨i, j, a, b, ha, hb, rfl⟩)
private def liftLocalExt {M : Type*} [AddCommGroup M] [Module F M] (𝒱 : ZMod 2 → Submodule F V)
    (B : V →ₗ[F] V →ₗ[F] M)
    (hskew : ∀ {i j : ZMod 2} {a b : V}, a ∈ 𝒱 i → b ∈ 𝒱 j → B a b + koszulSign i j • B b a = 0)
    (hself : ∀ {a : V}, a ∈ 𝒱 0 → B a a = 0) : LocalExtSq F 𝒱 →ₗ[F] M :=
  (localExtRel F 𝒱).liftQ (TensorProduct.lift B) <| by
    rw [localExtRel, Submodule.span_le]; rintro _ (⟨i, j, a, b, ha, hb, rfl⟩ | ⟨a, ha, rfl⟩)
    · simpa [map_units_smul] using hskew ha hb
    · simpa using hself ha
private lemma exists_localExtGrading (𝒜 : ZMod 2 → Submodule F V) [DirectSum.Decomposition 𝒜] :
    ∃ (𝒲 : ZMod 2 → Submodule F (LocalExtSq F 𝒜)) (_ : DirectSum.Decomposition 𝒲),
      ∀ {i j : ZMod 2} {a b : V}, a ∈ 𝒜 i → b ∈ 𝒜 j → localWedge 𝒜 a b ∈ 𝒲 (i + j) := by
  let B₀ : V →ₗ[F] V →ₗ[F] LocalExtSq F 𝒜 := LinearMap.mk₂ F
    (fun a b ↦ localWedge 𝒜 (proj 𝒜 0 a) (proj 𝒜 0 b) + localWedge 𝒜 (proj 𝒜 1 a) (proj 𝒜 1 b))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_add])
    (fun _ _ _ ↦ by simp only [map_add]; abel) (fun _ _ _ ↦ by simp only [map_smul, smul_add])
  have hB₀ : ∀ {i j : ZMod 2} {a b : V}, a ∈ 𝒜 i → b ∈ 𝒜 j →
      B₀ a b = if i = j then localWedge 𝒜 a b else 0 := fun {i j a b} ha hb ↦ by
    change localWedge 𝒜 (proj 𝒜 0 a) (proj 𝒜 0 b) + localWedge 𝒜 (proj 𝒜 1 a) (proj 𝒜 1 b) = _
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · simp [proj_of_mem_same 𝒜 ha, proj_of_mem_same 𝒜 hb, proj_of_mem_ne 𝒜 ha h01]
    · simp [proj_of_mem_ne 𝒜 hb h01.symm, proj_of_mem_ne 𝒜 ha h01]
    · simp [proj_of_mem_ne 𝒜 ha h01.symm, proj_of_mem_ne 𝒜 hb h01]
    · simp [proj_of_mem_same 𝒜 ha, proj_of_mem_same 𝒜 hb, proj_of_mem_ne 𝒜 ha h01.symm]
  let q₀ : LocalExtSq F 𝒜 →ₗ[F] LocalExtSq F 𝒜 := liftLocalExt 𝒜 B₀
    (fun {i j a b} ha hb ↦ by
      rw [hB₀ ha hb, hB₀ hb ha]; by_cases h : i = j
      · subst h; simp only [↓reduceIte]; rw [localWedge_skew 𝒜 ha hb, neg_add_cancel]
      · simp [h, Ne.symm h])
    (fun {a} ha ↦ by
      rw [hB₀ ha ha]; simp only [↓reduceIte]
      exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span (Or.inr ⟨a, ha, rfl⟩)))
  have hidem : q₀.comp q₀ = q₀ := Submodule.linearMap_qext _ (TensorProduct.ext' fun x y ↦ by
    have h : ∀ {i j : ZMod 2} {a b : V}, a ∈ 𝒜 i → b ∈ 𝒜 j →
        q₀ (q₀ (localWedge 𝒜 a b)) = q₀ (localWedge 𝒜 a b) := fun ha hb ↦ by
      change q₀ (B₀ _ _) = B₀ _ _; rw [hB₀ ha hb]; split_ifs with hij
      · change B₀ _ _ = _; rw [hB₀ ha hb, ite_eq_left_iff.mpr fun hn ↦ absurd hij hn]
      · exact map_zero _
    change q₀ (q₀ (localWedge 𝒜 x y)) = q₀ (localWedge 𝒜 x y)
    rw [← proj_zero_add_proj_one 𝒜 x, ← proj_zero_add_proj_one 𝒜 y]
    simp only [map_add, LinearMap.add_apply, h (proj_mem 𝒜 0 x) (proj_mem 𝒜 0 y),
      h (proj_mem 𝒜 0 x) (proj_mem 𝒜 1 y), h (proj_mem 𝒜 1 x) (proj_mem 𝒜 0 y),
      h (proj_mem 𝒜 1 x) (proj_mem 𝒜 1 y)])
  refine ⟨Superalgebra.complGrading (LinearMap.range q₀) (LinearMap.ker q₀),
    Superalgebra.decompositionComplGrading ⟨disjoint_iff_inf_le.mpr fun _ ⟨⟨u, hu⟩, hk⟩ ↦ by
        rw [Submodule.mem_bot, ← hu, ← LinearMap.congr_fun hidem u, LinearMap.comp_apply, hu,
          LinearMap.mem_ker.mp hk], codisjoint_iff_le_sup.mpr fun x _ ↦ by
        rw [show x = q₀ x + (x - q₀ x) by abel]; exact Submodule.add_mem_sup ⟨x, rfl⟩
          (LinearMap.mem_ker.mpr <| by rw [map_sub, ← LinearMap.comp_apply, hidem, sub_self])⟩,
    fun {i j a b} ha hb ↦ ?_⟩
  have hq : q₀ (localWedge 𝒜 a b) = if i = j then localWedge 𝒜 a b else 0 := hB₀ ha hb
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
  · exact ⟨localWedge 𝒜 a b, by simpa using hq⟩
  · exact LinearMap.mem_ker.mpr (by simpa using hq)
  · exact LinearMap.mem_ker.mpr (by simpa using hq)
  · rw [show (1 : ZMod 2) + 1 = 0 by decide, Superalgebra.complGrading_zero]
    exact ⟨localWedge 𝒜 a b, by simpa using hq⟩
end LocalExt
section AbelianSchurMultiplier
variable {F : Type u} {A : Type u} {F' : Type*} [Field F] [NeZero (2 : F)] [AddCommGroup A]
  [Module F A] [FiniteDimensional F A] [AddCommGroup F'] [Module F F']
  {𝒜 : ZMod 2 → Submodule F A} {ℱ : ZMod 2 → Submodule F F'} [DirectSum.Decomposition 𝒜]
  [LieSuperalgebra F 𝒜] [DirectSum.Decomposition ℱ] [LieSuperalgebra F ℱ]

private lemma exists_abelianIsoSuperExterior (hab : IsAbelian 𝒜)
    (P : FreePresentation.{u, u, _, u} 𝒜 ℱ) :
    ∃ e : schurMultiplier P ≃ₗ[F] SuperExteriorSquare F 𝒜,
      ∀ (x y : F') (hmem : bracket ℱ x y ∈ derivedSubmodule ℱ ⊓ P.π.kerSubmodule),
        e (schurMultiplier.mk P ⟨bracket ℱ x y, hmem⟩) = superWedge F 𝒜 (P.π x) (P.π y) := by
  have hmem_br : ∀ x y : F', bracket ℱ x y ∈ derivedSubmodule ℱ ⊓ P.π.kerSubmodule := fun x y ↦
    ⟨bracket_mem_derivedSubmodule ℱ x y,
      P.π.mem_kerSubmodule_iff.mpr (by rw [P.π.map_bracket]; exact (isAbelian_iff 𝒜).mp hab _ _)⟩
  let qMk : ↥(derivedSubmodule ℱ ⊓ P.π.kerSubmodule) →ₗ[F] schurMultiplier P :=
    ((bracketIdeal ℱ P.π.kerSubmodule).comap (derivedSubmodule ℱ ⊓ P.π.kerSubmodule).subtype).mkQ
  have hqMk : ∀ z, qMk z = schurMultiplier.mk P z := fun z ↦ (schurMultiplier.mk_def P z).symm
  let incl := Submodule.inclusion (le_inf le_rfl ((derivedSubmodule_le_iff ℱ).mpr fun x y ↦
    (hmem_br x y).2))
  have hvanish : ∀ f : schurMultiplier P →ₗ[F] schurMultiplier P,
      (∀ x y : F', f (schurMultiplier.mk P ⟨bracket ℱ x y, hmem_br x y⟩) = 0) → f = 0 :=
    fun f hf ↦ LinearMap.ext fun m ↦ by
      have hD : derivedSubmodule ℱ ≤ (LinearMap.ker (f.comp (qMk.comp incl))).map
          (derivedSubmodule ℱ).subtype := (derivedSubmodule_le_iff ℱ).mpr fun x y ↦
        ⟨⟨bracket ℱ x y, bracket_mem_derivedSubmodule ℱ x y⟩, by
          change f (qMk ⟨bracket ℱ x y, hmem_br x y⟩) = 0; rw [hqMk]; exact hf x y, rfl⟩
      rcases schurMultiplier.mk_surjective P m with ⟨⟨z, hzD, hzK⟩, rfl⟩
      rcases hD hzD with ⟨⟨z', hz'⟩, hker, hzz'⟩
      rw [LinearMap.zero_apply, ← hqMk,
        show (⟨z, hzD, hzK⟩ : ↥(derivedSubmodule ℱ ⊓ P.π.kerSubmodule)) =
          incl ⟨z', hz'⟩ from Subtype.ext hzz'.symm]
      exact LinearMap.mem_ker.mp hker
  have hπ_hom : ∀ d : ZMod 2, ∃ s : ↥(𝒜 d) →ₗ[F] ↥(ℱ d), ∀ a, P.π (s a).1 = a.1 := fun d ↦ by
    obtain ⟨s, hs⟩ := ((P.π.toLinearMap.comp (ℱ d).subtype).codRestrict (𝒜 d)
      fun x ↦ P.π.map_mem_grading x.2).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr
        fun a ↦ by rcases P.surjective a.1 with ⟨x, hx⟩; exact ⟨⟨proj ℱ d x, proj_mem ℱ d x⟩,
          Subtype.ext <| by change P.π (proj ℱ d x) = a.1; rw [← P.π.proj_map d x, hx,
            proj_of_mem_same 𝒜 a.2]⟩)
    exact ⟨s, fun a ↦ congrArg Subtype.val (LinearMap.congr_fun hs a)⟩
  obtain ⟨s₀, hs₀⟩ := hπ_hom 0; obtain ⟨s₁, hs₁⟩ := hπ_hom 1
  let s : A →ₗ[F] F' :=
    (ℱ 0).subtype.comp (s₀.comp ((proj 𝒜 0).codRestrict (𝒜 0) (proj_mem 𝒜 0))) +
    (ℱ 1).subtype.comp (s₁.comp ((proj 𝒜 1).codRestrict (𝒜 1) (proj_mem 𝒜 1)))
  have hs : ∀ a : A, P.π (s a) = a := fun a ↦ by
    simp only [s, LinearMap.add_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      LinearMap.codRestrict_apply, map_add, hs₀, hs₁, proj_zero_add_proj_one]
  have hs_mem : ∀ {d : ZMod 2} {a : A}, a ∈ 𝒜 d → s a ∈ ℱ d := fun {d a} ha ↦ by
    have h0 : ∀ {k l : ZMod 2}, a ∈ 𝒜 k → k ≠ l →
        (⟨proj 𝒜 l a, proj_mem 𝒜 l a⟩ : ↥(𝒜 l)) = 0 :=
          fun hk hne ↦ Subtype.ext (proj_of_mem_ne 𝒜 hk hne)
    rcases eq_zero_or_eq_one d with rfl | rfl
    · change (s₀ _).1 + (s₁ ⟨proj 𝒜 1 a, _⟩).1 ∈ ℱ 0
      rw [h0 ha (by decide), map_zero, Submodule.coe_zero, add_zero]; exact (s₀ _).2
    · change (s₀ ⟨proj 𝒜 0 a, _⟩).1 + (s₁ _).1 ∈ ℱ 1
      rw [h0 ha (by decide), map_zero, Submodule.coe_zero, zero_add]; exact (s₁ _).2
  let bwd : LocalExtSq F 𝒜 →ₗ[F] schurMultiplier P := liftLocalExt 𝒜
    (LinearMap.mk₂ F (fun a b ↦ qMk ⟨bracket ℱ (s a) (s b), hmem_br _ _⟩)
      (fun _ _ _ ↦ by rw [← map_add]; exact congrArg qMk (Subtype.ext (by simp)))
      (fun _ _ _ ↦ by rw [← map_smul]; exact congrArg qMk (Subtype.ext (by simp)))
      (fun _ _ _ ↦ by rw [← map_add]; exact congrArg qMk (Subtype.ext (by simp)))
      (fun _ _ _ ↦ by rw [← map_smul]; exact congrArg qMk (Subtype.ext (by simp))))
    (fun {i j a b} ha hb ↦ by
      change qMk _ + koszulSign i j • qMk _ = 0; rw [← map_units_smul, ← map_add]
      convert map_zero qMk; apply Subtype.ext
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_zero]
      rw [bracket_skew (hs_mem ha) (hs_mem hb), neg_add_cancel])
    (fun {a} ha ↦ by
      change qMk ⟨bracket ℱ (s a) (s a), _⟩ = 0
      convert map_zero qMk; exact bracket_self_even (hs_mem ha))
  have hbwd : ∀ x y : F', bwd (localWedge 𝒜 (P.π x) (P.π y)) =
      schurMultiplier.mk P ⟨bracket ℱ x y, hmem_br x y⟩ := fun x y ↦ by
    rw [show bwd (localWedge 𝒜 (P.π x) (P.π y)) =
      schurMultiplier.mk P ⟨bracket ℱ (s (P.π x)) (s (P.π y)), hmem_br _ _⟩ by rw [← hqMk]; rfl,
      schurMultiplier.mk_eq_iff, show bracket ℱ (s (P.π x)) (s (P.π y)) - bracket ℱ x y =
        bracket ℱ (s (P.π x) - x) (s (P.π y)) + bracket ℱ x (s (P.π y) - y) by
          simp only [map_sub, LinearMap.sub_apply]; abel]
    exact add_mem
      (bracket_mem_bracketIdeal_right ℱ P.π.isGradedIdeal_kerSubmodule.isGradedSubmodule
        (P.π.mem_kerSubmodule_iff.mpr (by rw [map_sub, hs, sub_self])) _)
      (bracket_mem_bracketIdeal ℱ x
        (P.π.mem_kerSubmodule_iff.mpr (by rw [map_sub, hs, sub_self])))
  let toExt : LocalExtSq F 𝒜 →ₗ[F] SuperExteriorSquare F 𝒜 := liftLocalExt 𝒜 (superWedge F 𝒜)
    (fun ha hb ↦ by rw [superWedge_skew 𝒜 ha hb, neg_add_cancel]) (superWedge_self_even 𝒜)
  by_cases htop : localExtRel F 𝒜 = ⊤
  · have : Subsingleton (LocalExtSq F 𝒜) := Submodule.Quotient.subsingleton_iff.mpr htop
    have : Subsingleton (SuperExteriorSquare F 𝒜) := Function.Surjective.subsingleton (f := toExt)
      fun q ↦ by
        rcases Submodule.Quotient.mk_surjective _ q with ⟨t, rfl⟩
        exact TensorProduct.inductionOn (motive := fun x ↦ ∃ a, toExt a =
            (superExteriorRelSubmodule F 𝒜).mkQ x) t (fun u v ↦ ⟨localWedge 𝒜 u v, rfl⟩)
          (fun _ _ ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b, by rw [map_add, map_add, ha, hb]⟩)
    have : Subsingleton (schurMultiplier P) := subsingleton_iff_forall_eq 0 |>.mpr fun m ↦
      LinearMap.congr_fun (hvanish LinearMap.id fun x y ↦ by
        rw [LinearMap.id_apply, ← hbwd, Subsingleton.elim (localWedge 𝒜 _ _) 0, map_zero]) m
    exact ⟨LinearEquiv.ofLinearMap 0 0 (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)
      (LinearMap.ext fun _ ↦ Subsingleton.elim _ _), fun _ _ _ ↦ Subsingleton.elim _ _⟩
  · have hntV : Nontrivial A := by
      by_contra h; rw [not_nontrivial_iff_subsingleton] at h
      exact htop (eq_top_iff.mpr fun t _ ↦ TensorProduct.inductionOn (motive := fun x ↦
        x ∈ localExtRel F 𝒜) t (fun u _ ↦ by
          rw [Subsingleton.elim u 0, TensorProduct.zero_tmul]; exact zero_mem _) fun _ _ ↦ add_mem)
    obtain ⟨𝒲, hdecW, hgrW⟩ := exists_localExtGrading 𝒜
    let obj : SSKEObj.{u} F := ⟨A, inferInstance, inferInstance, inferInstance, hntV, 𝒜,
      inferInstance, LocalExtSq F 𝒜, inferInstance, inferInstance, inferInstance,
      Submodule.Quotient.nontrivial_iff.mpr htop, 𝒲, hdecW, localWedge 𝒜,
      isGradingPreservingBilinear_iff.mpr fun _ _ _ _ ha hb ↦ hgrW ha hb,
      isSkewSuperSymmetricBilinear_iff.mpr fun _ _ _ _ ha hb ↦ localWedge_skew 𝒜 ha hb,
      eq_top_iff.mpr fun q _ ↦ by
        rcases Submodule.Quotient.mk_surjective _ q with ⟨t, rfl⟩
        exact TensorProduct.inductionOn (motive := fun x ↦ (localExtRel F 𝒜).mkQ x ∈
            Submodule.span F {y : LocalExtSq F 𝒜 | ∃ u v : A, localWedge 𝒜 u v = y}) t
          (fun u v ↦ Submodule.subset_span ⟨u, v, rfl⟩)
          (fun _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)⟩
    let _ := hdecW; let _ := decompositionDirectProdGrading obj.𝒱 obj.𝒲
    let _ := ofSSKELieSuperalgebra obj
    let fstHom : Hom _ (directProdGrading obj.𝒱 obj.𝒲) 𝒜 :=
      ⟨LinearMap.fst F A (LocalExtSq F 𝒜), fun _ _ hx ↦ (mem_directProdGrading_iff.mp hx).1,
        fun p q ↦ by
          change ((ofSSKELieSuperalgebra obj).bracket p q).1 = bracket 𝒜 p.1 q.1
          rw [ofSSKELieSuperalgebra_bracket_apply]; exact ((isAbelian_iff 𝒜).mp hab p.1 q.1).symm⟩
    obtain ⟨φ, hφ⟩ := P.lifting (directProdGrading obj.𝒱 obj.𝒲) fstHom fun a ↦ ⟨(a, 0), rfl⟩
    have hφ_snd : ∀ x y : F', (φ (bracket ℱ x y)).2 = localWedge 𝒜 (P.π x) (P.π y) := fun x y ↦ by
      have hf : ∀ z : F', (φ z).1 = P.π z := fun z ↦
        (Hom.comp_apply fstHom φ z).symm.trans (congrArg (fun g : Hom _ ℱ 𝒜 ↦ g z) hφ)
      rw [φ.map_bracket]; change ((ofSSKELieSuperalgebra obj).bracket (φ x) (φ y)).2 = _
      rw [ofSSKELieSuperalgebra_bracket_apply]; change localWedge 𝒜 (φ x).1 (φ y).1 = _
      rw [hf x, hf y]
    let fwd : schurMultiplier P →ₗ[F] LocalExtSq F 𝒜 :=
      ((bracketIdeal ℱ P.π.kerSubmodule).comap
          (derivedSubmodule ℱ ⊓ P.π.kerSubmodule).subtype).liftQ
        ((LinearMap.snd F A (LocalExtSq F 𝒜)).comp
          (φ.toLinearMap.comp (derivedSubmodule ℱ ⊓ P.π.kerSubmodule).subtype)) (fun _ hz ↦
          ((bracketIdeal_le_iff ℱ (T := LinearMap.ker
            ((LinearMap.snd F A (LocalExtSq F 𝒜)).comp φ.toLinearMap))).mpr fun x y hy ↦ by
            change (φ (bracket ℱ x y)).2 = 0
            rw [hφ_snd, P.π.mem_kerSubmodule_iff.mp hy, map_zero]) hz)
    have hfwd : ∀ (x y : F') (hm : bracket ℱ x y ∈ derivedSubmodule ℱ ⊓ P.π.kerSubmodule),
        fwd (schurMultiplier.mk P ⟨bracket ℱ x y, hm⟩) = localWedge 𝒜 (P.π x) (P.π y) :=
      fun x y _ ↦ by rw [schurMultiplier.mk_def]; exact hφ_snd x y
    let e₁ : schurMultiplier P ≃ₗ[F] LocalExtSq F 𝒜 := LinearEquiv.ofLinearMap fwd bwd
      (Submodule.linearMap_qext _ (TensorProduct.ext' fun u v ↦ by
        rcases P.surjective u with ⟨x, rfl⟩; rcases P.surjective v with ⟨y, rfl⟩
        change fwd (bwd (localWedge 𝒜 (P.π x) (P.π y))) = _; rw [hbwd, hfwd]; rfl))
      (sub_eq_zero.mp <| hvanish (bwd.comp fwd - LinearMap.id) fun x y ↦ by
        rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, hfwd, hbwd, sub_self])
    let e₂ : LocalExtSq F 𝒜 ≃ₗ[F] SuperExteriorSquare F 𝒜 :=
      LinearEquiv.ofLinearMap toExt (superExteriorMap obj)
        (Submodule.linearMap_qext _ (TensorProduct.ext' fun u v ↦ by
          change toExt (superExteriorMap obj (superWedge F 𝒜 u v)) = superWedge F 𝒜 u v
          rw [superExteriorMap_superWedge]; rfl))
        (Submodule.linearMap_qext _ (TensorProduct.ext' fun u v ↦
          superExteriorMap_superWedge obj u v))
    exact ⟨e₁.trans e₂, fun x y hm ↦ by
      rw [LinearEquiv.trans_apply]; change toExt (fwd _) = _; rw [hfwd]; rfl⟩

/-- Canonical `F`-linear isomorphism `schurMultiplier P ≃ₗ[F] SuperExteriorSquare F 𝒜` for any
free presentation `P` of a finite-dimensional abelian Lie superalgebra `(A, 𝒜)` over a field `F`
of characteristic `≠ 2`. -/
noncomputable def abelianSchurMultiplierIsoSuperExterior (hab : IsAbelian 𝒜)
    (P : FreePresentation.{u, u, _, u} 𝒜 ℱ) : schurMultiplier P ≃ₗ[F] SuperExteriorSquare F 𝒜 :=
  Classical.choose (exists_abelianIsoSuperExterior hab P)

/-- Evaluation of `abelianSchurMultiplierIsoSuperExterior` on a bracket generator. -/
@[simp] theorem abelianSchurMultiplierIsoSuperExterior_mk_bracket (hab : IsAbelian 𝒜)
    (P : FreePresentation.{u, u, _, u} 𝒜 ℱ) (x y : F')
    (hmem : bracket ℱ x y ∈ derivedSubmodule ℱ ⊓ P.π.kerSubmodule) :
    abelianSchurMultiplierIsoSuperExterior hab P (schurMultiplier.mk P ⟨bracket ℱ x y, hmem⟩) =
      superWedge F 𝒜 (P.π x) (P.π y) :=
  Classical.choose_spec (exists_abelianIsoSuperExterior hab P) x y hmem

/-- Evaluation of `(abelianSchurMultiplierIsoSuperExterior hab P).symm` on a wedge generator. -/
@[simp] theorem abelianSchurMultiplierIsoSuperExterior_symm_superWedge (hab : IsAbelian 𝒜)
    (P : FreePresentation.{u, u, _, u} 𝒜 ℱ) (x y : F')
    (hmem : bracket ℱ x y ∈ derivedSubmodule ℱ ⊓ P.π.kerSubmodule) :
    (abelianSchurMultiplierIsoSuperExterior hab P).symm (superWedge F 𝒜 (P.π x) (P.π y)) =
      schurMultiplier.mk P ⟨bracket ℱ x y, hmem⟩ :=
  (abelianSchurMultiplierIsoSuperExterior hab P).symm_apply_eq.mpr
    (abelianSchurMultiplierIsoSuperExterior_mk_bracket hab P x y hmem).symm

end AbelianSchurMultiplier

/-! ### Section 2: Multiplier, Epicenter, Capability, and Quotients via $\mathcal{SSKE}$ -/

section SSKEMultiplierEpicenter

variable {F : Type u} [Field F]

/-- The jacobiator submodule `jacobiatorSubmodule (toSSKEObj L)` coincides with
`ganeaJacobiSubmodule L.grading` for every class-two nilpotent Lie superalgebra `L : SN2Obj F`. -/
theorem jacobiatorSubmodule_toSSKEObj_eq_ganeaJacobiSubmodule (L : SN2Obj.{u} F) :
    jacobiatorSubmodule (toSSKEObj L) = ganeaJacobiSubmodule L.grading := by
  have hf_mk : ∀ x y : L.carrier, (toSSKEObj L).f ((derivedSubmodule L.grading).mkQ x)
      ((derivedSubmodule L.grading).mkQ y) =
      ⟨bracket L.grading x y, bracket_mem_derivedSubmodule L.grading x y⟩ := toSSKEBilinearMap_mkQ L
  refine le_antisymm ((jacobiatorSubmodule_le_iff (toSSKEObj L)).mpr fun i j k a b c ha hb hc ↦ by
      rcases mem_quotientGrading_iff.mp ha with ⟨x, hx, rfl⟩
      rcases mem_quotientGrading_iff.mp hb with ⟨y, hy, rfl⟩
      rcases mem_quotientGrading_iff.mp hc with ⟨z, hz, rfl⟩
      change _ ∈ ganeaJacobiSubmodule L.grading
      simp only [← Submodule.mkQ_apply]
      rw [hf_mk y z, hf_mk z x, hf_mk x y, ganeaJacobiSubmodule_def]
      exact Submodule.subset_span ⟨i, j, k, x, y, z, hx, hy, hz, by ac_rfl⟩)
    (by
      rw [ganeaJacobiSubmodule_def]; refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, j, k, x, y, z, hx, hy, hz, rfl⟩
      have hmem := jacobiatorGen_mem_jacobiatorSubmodule (toSSKEObj L)
        (mkQ_mem_quotientGrading _ _ hx) (mkQ_mem_quotientGrading _ _ hy)
        (mkQ_mem_quotientGrading _ _ hz)
      rw [hf_mk y z, hf_mk z x, hf_mk x y] at hmem
      have hcyc : ∀ a b c : (L.carrier ⧸ derivedSubmodule L.grading) ⊗[F]
          ↥(derivedSubmodule L.grading), c + a + b = a + b + c := fun _ _ _ ↦ by ac_rfl
      exact (hcyc _ _ _).symm ▸ hmem)

/-- Isomorphism `schurMultiplier P ≃ₗ[F] sskeSchurMultiplier (toSSKEObj L)` identifying the Schur
multiplier of a class-two nilpotent Lie superalgebra `L : SN2Obj F` with that of its associated
skew-supersymmetric bilinear map `toSSKEObj L`. -/
noncomputable def schurMultiplierIsoSSKE [NeZero (2 : F)] (L : SN2Obj.{u} F) {F' : Type u}
    [AddCommGroup F'] [Module F F'] {ℱ : ZMod 2 → Submodule F F'} [DirectSum.Decomposition ℱ]
    [LieSuperalgebra F ℱ] (P : FreePresentation.{u, u, u, u} L.grading ℱ) :
    schurMultiplier P ≃ₗ[F] sskeSchurMultiplier (toSSKEObj L) :=
  let hD := isGradedIdeal_derivedSubmodule L.grading
  let hDZ := derivedSubmodule_le_centerSubmodule_of_isNilpotentOfClassTwo L.isNilpotentOfClassTwo
  let _ := decompositionQuotientGrading L.grading hD.isGradedSubmodule
  let _ := LieSuperalgebra.quotientLieSuperalgebra L.grading hD
  let ξ := quotientMultiplierMap P hD; let ζ := transgressionMap P hD hDZ
  let β := ganeaMap P L.isNilpotentOfClassTwo
  have hseq := ganea_exact_sequence P L.isNilpotentOfClassTwo
  have hab : IsAbelian (quotientGrading L.grading (derivedSubmodule L.grading)) :=
    (isAbelian_iff _).mpr fun u v ↦ by
      rcases Submodule.Quotient.mk_surjective _ u with ⟨x, rfl⟩
      rcases Submodule.Quotient.mk_surjective _ v with ⟨y, rfl⟩
      change (LieSuperalgebra.quotientLieSuperalgebra L.grading hD).bracket
        (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = 0
      rw [quotientLieSuperalgebra_bracket_mk L.grading hD x y, Submodule.Quotient.mk_eq_zero]
      exact bracket_mem_derivedSubmodule L.grading x y
  let eAb : schurMultiplier (P.quotient hD) ≃ₗ[F] SuperExteriorSquare F (toSSKEObj L).𝒱 :=
    abelianSchurMultiplierIsoSuperExterior hab (P.quotient hD)
  let _ : Module.Finite F (schurMultiplier (P.quotient hD)) := Module.Finite.equiv eAb.symm
  let eW : ↥(derivedSubmodule L.grading ⊓ derivedSubmodule L.grading) ≃ₗ[F] (toSSKEObj L).W :=
    LinearEquiv.ofEq _ _ (inf_idem _)
  have hfin_ker : Module.finrank F ↥(LinearMap.ker ζ) =
      Module.finrank F ↥(LinearMap.ker (superExteriorMap (toSSKEObj L))) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker ζ
    have h2 := LinearMap.finrank_range_add_finrank_ker (superExteriorMap (toSSKEObj L))
    rw [LinearMap.range_eq_top.mpr hseq.1, finrank_top, eW.finrank_eq, eAb.finrank_eq] at h1
    rw [LinearMap.range_eq_top.mpr (superExteriorMap_surjective (toSSKEObj L)), finrank_top] at h2
    omega
  let K := Classical.choose (Submodule.exists_isCompl (LinearMap.ker ξ))
  have hK : IsCompl (LinearMap.ker ξ) K := Classical.choose_spec _
  let eLeft : ↥(LinearMap.ker ξ) ≃ₗ[F]
      (((toSSKEObj L).V ⊗[F] (toSSKEObj L).W) ⧸ jacobiatorSubmodule (toSSKEObj L)) :=
    (LinearEquiv.ofEq _ _ hseq.2.2.1.symm).trans (β.quotKerEquivRange.symm.trans
      (Submodule.quotEquivOfEq _ _ (hseq.2.2.2.trans
        (jacobiatorSubmodule_toSSKEObj_eq_ganeaJacobiSubmodule L).symm)))
  let eRight : ↥K ≃ₗ[F] ↥(LinearMap.ker (superExteriorMap (toSSKEObj L))) :=
    ((Submodule.quotientEquivOfIsCompl (LinearMap.ker ξ) K hK).symm.trans ξ.quotKerEquivRange).trans
      ((LinearEquiv.ofEq _ _ hseq.2.1).trans (LinearEquiv.ofFinrankEq _ _ hfin_ker))
  (Submodule.prodEquivOfIsCompl (LinearMap.ker ξ) K hK).symm.trans (eLeft.prodCongr eRight)

/-- Pullback of `epicenter.{u} L.grading` along the inclusion `[L, L] ↪ L` equals
`sskeEpicenter (toSSKEObj L)`. -/
theorem epicenter_comap_eq_sskeEpicenter [NeZero (2 : F)] (L : SN2Obj.{u} F) :
    (epicenter.{u} L.grading).comap (derivedSubmodule L.grading).subtype =
      sskeEpicenter (toSSKEObj L) := by
  let P := FreePresentation.canonical L.grading; ext w
  rw [Submodule.mem_comap, Submodule.subtype_apply,
    mem_epicenter_iff_ker_ganea P L.isNilpotentOfClassTwo,
    ker_ganeaMap_eq_ganeaJacobiSubmodule P L.isNilpotentOfClassTwo]
  have hjac := (jacobiatorSubmodule_toSSKEObj_eq_ganeaJacobiSubmodule L).symm
  refine ⟨fun ⟨_, h⟩ ↦ (mem_sskeEpicenter_iff (toSSKEObj L)).mpr fun k x hx ↦ ?_,
    fun h ↦ ⟨w.2, fun k r hr ↦ hjac.symm ▸ (mem_sskeEpicenter_iff (toSSKEObj L)).mp h k
      ((derivedSubmodule L.grading).mkQ r) (mkQ_mem_quotientGrading _ _ hr)⟩⟩
  rcases mem_quotientGrading_iff.mp hx with ⟨r, hr, rfl⟩; exact hjac ▸ h k r hr

/-- The epicenter `epicenter.{u} L.grading` equals the image of `sskeEpicenter (toSSKEObj L)`
under the inclusion `[L, L] ↪ L`. -/
theorem epicenter_eq_map_sskeEpicenter [NeZero (2 : F)] (L : SN2Obj.{u} F) :
    epicenter.{u} L.grading =
      (sskeEpicenter (toSSKEObj L)).map (derivedSubmodule L.grading).subtype := by
  rw [← epicenter_comap_eq_sskeEpicenter L, Submodule.map_comap_subtype, inf_eq_right.mpr
    (epicenter_le_derivedSubmodule_of_isNilpotentOfClassTwo L.isNilpotentOfClassTwo)]

/-- A class-two nilpotent Lie superalgebra `L : SN2Obj F` over a field of characteristic `≠ 2` is
capable if and only if `sskeEpicenter (toSSKEObj L) = ⊥`. -/
theorem isCapable_iff_sskeEpicenter_eq_bot [NeZero (2 : F)] (L : SN2Obj.{u} F) :
    IsCapable.{u} L.grading ↔ sskeEpicenter (toSSKEObj L) = ⊥ := by
  rw [isCapable_iff_epicenter_eq_bot, epicenter_eq_map_sskeEpicenter L]
  refine ⟨fun h ↦ eq_bot_iff.mpr fun w hw ↦ (Submodule.mem_bot F).mpr <| Subtype.ext <|
    (Submodule.mem_bot F).mp (h ▸ Submodule.mem_map_of_mem hw), fun h ↦ ?_⟩
  rw [h]; exact Submodule.map_bot _

private lemma map_sskeEpicenter_le_of_maps {A B : SSKEObj.{u} F} (eV : A.V →ₗ[F] B.V)
    (eW : A.W →ₗ[F] B.W) (hgr : ∀ {i : ZMod 2} {a : A.V}, a ∈ A.𝒱 i → eV a ∈ B.𝒱 i)
    (hsurj : ∀ (k : ZMod 2) (u : B.V), u ∈ B.𝒱 k → ∃ a ∈ A.𝒱 k, eV a = u)
    (hf : ∀ a b : A.V, eW (A.f a b) = B.f (eV a) (eV b)) :
    (sskeEpicenter A).map eW ≤ sskeEpicenter B := by
  have hη : jacobiatorSubmodule A ≤ (jacobiatorSubmodule B).comap (TensorProduct.map eV eW) :=
    (jacobiatorSubmodule_le_iff A).mpr fun i j k a b c ha hb hc ↦ by
      change TensorProduct.map eV eW _ ∈ jacobiatorSubmodule B
      simp only [map_add, map_units_smul, TensorProduct.map_tmul, hf]
      exact jacobiatorGen_mem_jacobiatorSubmodule B (hgr ha) (hgr hb) (hgr hc)
  rintro _ ⟨w, hw, rfl⟩; refine (mem_sskeEpicenter_iff B).mpr fun k u hu ↦ ?_
  rcases hsurj k u hu with ⟨a, ha, rfl⟩; exact hη ((mem_sskeEpicenter_iff A).mp hw k a ha)
private lemma derivedSubmodule_quotient_eq (L : SN2Obj.{u} F) {H : Submodule F L.carrier}
    (hH : IsGradedIdeal L.grading H) :
    let _ := decompositionQuotientGrading L.grading hH.isGradedSubmodule
    let _ := LieSuperalgebra.quotientLieSuperalgebra L.grading hH
    derivedSubmodule (quotientGrading L.grading H) = (derivedSubmodule L.grading).map H.mkQ := by
  intro _ _; rw [← show (LieSuperalgebra.mkQ L.grading hH).toLinearMap = H.mkQ from
    LinearMap.ext (LieSuperalgebra.mkQ_apply L.grading hH)]
  exact ((LieSuperalgebra.mkQ L.grading hH).map_derivedSubmodule_eq_of_surjective
    (LieSuperalgebra.mkQ_surjective L.grading hH)).symm
private noncomputable def quotientSN2Obj (L : SN2Obj.{u} F) {H : Submodule F L.carrier}
    (hH : IsGradedIdeal L.grading H) (hH_le : H ≤ derivedSubmodule L.grading)
    (hNe : H ≠ derivedSubmodule L.grading) : SN2Obj.{u} F :=
  let _ := decompositionQuotientGrading L.grading hH.isGradedSubmodule
  let _ := LieSuperalgebra.quotientLieSuperalgebra L.grading hH
  have hDbar := derivedSubmodule_quotient_eq L hH
  ⟨L.carrier ⧸ H, inferInstance, inferInstance, inferInstance, quotientGrading L.grading H,
    inferInstance, inferInstance,
    (isNilpotentOfClassTwo_iff _).mpr ⟨fun hbot ↦ hNe (le_antisymm hH_le fun x hx ↦
      (Submodule.Quotient.mk_eq_zero H).mp
        ((Submodule.mem_bot F).mp (hbot ▸ hDbar ▸ Submodule.mem_map_of_mem hx))), fun q hq ↦ by
      rw [hDbar] at hq; rcases hq with ⟨x, hx, rfl⟩; rw [mem_centerSubmodule_iff]; intro q'
      rcases Submodule.Quotient.mk_surjective H q' with ⟨y, rfl⟩
      rw [Submodule.mkQ_apply]
      change (LieSuperalgebra.quotientLieSuperalgebra L.grading hH).bracket
        (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = 0
      rw [quotientLieSuperalgebra_bracket_mk L.grading hH x y, (mem_centerSubmodule_iff _).mp
        (derivedSubmodule_le_centerSubmodule_of_isNilpotentOfClassTwo L.isNilpotentOfClassTwo hx) y]
      rfl⟩⟩

/-- For any graded ideal `H ≤ [L, L]` of a class-two nilpotent Lie superalgebra `L : SN2Obj F`,
the image of the epicenter of `L` in `L ⧸ H` is contained in the epicenter of `L ⧸ H`. -/
theorem map_epicenter_le_epicenter_quotient [NeZero (2 : F)] (L : SN2Obj.{u} F)
    {H : Submodule F L.carrier} (hH : IsGradedIdeal L.grading H)
    (hH_le : H ≤ derivedSubmodule L.grading) :
    let _ := decompositionQuotientGrading L.grading hH.isGradedSubmodule
    let _ := LieSuperalgebra.quotientLieSuperalgebra L.grading hH
    (epicenter.{u} L.grading).map H.mkQ ≤ epicenter.{u} (quotientGrading L.grading H) := by
  intro _ _; by_cases hEq : H = derivedSubmodule L.grading
  · rintro _ ⟨z, hz, rfl⟩
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero H).mpr (hEq ▸
      epicenter_le_derivedSubmodule_of_isNilpotentOfClassTwo L.isNilpotentOfClassTwo hz)]
    exact zero_mem _
  · let Lbar := quotientSN2Obj L hH hH_le hEq; let mkH : L.carrier →ₗ[F] Lbar.carrier := H.mkQ
    have hDbar : derivedSubmodule Lbar.grading = (derivedSubmodule L.grading).map mkH :=
      derivedSubmodule_quotient_eq L hH
    let eV : (L.carrier ⧸ derivedSubmodule L.grading) →ₗ[F]
        (Lbar.carrier ⧸ derivedSubmodule Lbar.grading) :=
      (derivedSubmodule L.grading).liftQ ((derivedSubmodule Lbar.grading).mkQ.comp mkH)
        fun x hx ↦ LinearMap.mem_ker.mpr <| (Submodule.Quotient.mk_eq_zero _).mpr <|
          hDbar ▸ Submodule.mem_map_of_mem hx
    let eW : ↥(derivedSubmodule L.grading) →ₗ[F] ↥(derivedSubmodule Lbar.grading) :=
      (mkH.comp (derivedSubmodule L.grading).subtype).codRestrict
        (derivedSubmodule Lbar.grading) fun w ↦ hDbar ▸ Submodule.mem_map_of_mem w.2
    have hstep := map_sskeEpicenter_le_of_maps (A := toSSKEObj L) (B := toSSKEObj Lbar) eV eW
      (fun {_ a} ha ↦ by rcases mem_quotientGrading_iff.mp ha with ⟨x, hx, rfl⟩
                         exact mkQ_mem_quotientGrading _ _ (mkQ_mem_quotientGrading _ _ hx))
      (fun k u hu ↦ by
        rcases mem_quotientGrading_iff.mp hu with ⟨q, hq, rfl⟩
        rcases mem_quotientGrading_iff.mp hq with ⟨r, hr, rfl⟩
        exact ⟨(derivedSubmodule L.grading).mkQ r, mkQ_mem_quotientGrading _ _ hr, rfl⟩)
      (fun a b ↦ by
        rcases Submodule.Quotient.mk_surjective _ a with ⟨x, rfl⟩
        rcases Submodule.Quotient.mk_surjective _ b with ⟨y, rfl⟩; refine Subtype.ext ?_
        change mkH (toSSKEBilinearMap L (Submodule.Quotient.mk x) (Submodule.Quotient.mk y)).1 =
          (toSSKEBilinearMap Lbar (Submodule.Quotient.mk (mkH x))
            (Submodule.Quotient.mk (mkH y))).1
        rw [toSSKEBilinearMap_mkQ L x y, toSSKEBilinearMap_mkQ Lbar (mkH x) (mkH y)]
        exact (quotientLieSuperalgebra_bracket_mk L.grading hH x y).symm)
    rintro _ ⟨z, hz, rfl⟩
    have hzD := epicenter_le_derivedSubmodule_of_isNilpotentOfClassTwo L.isNilpotentOfClassTwo hz
    change mkH z ∈ epicenter.{u} Lbar.grading; rw [epicenter_eq_map_sskeEpicenter Lbar]
    exact ⟨eW ⟨z, hzD⟩, hstep ⟨⟨z, hzD⟩, (epicenter_comap_eq_sskeEpicenter L).symm ▸ hz, rfl⟩, rfl⟩

end SSKEMultiplierEpicenter

end Papers.arxiv_2303_15088
