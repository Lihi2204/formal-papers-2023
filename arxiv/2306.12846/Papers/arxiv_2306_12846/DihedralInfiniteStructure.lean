module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongsheng Hu, "Reflection Representations
   of Coxeter Groups and Homology of Coxeter Graphs", arXiv:2306.12846v2,
   https://arxiv.org/abs/2306.12846v2, DOI: https://doi.org/10.1007/s10468-023-10242-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Rep.EquivariantEndomorphism
public import Papers.arxiv_2306_12846.DihedralInfinite
public import TauCeti.RepresentationTheory.Irreducible

import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Structure of Two-Dimensional Infinite Dihedral Representations

This module analyzes the subrepresentation/quotient structure, endomorphism algebras, and
indecomposability classification of representations of `DihedralGroup 0`, corresponding to the
structural and indecomposability results in Section 2.2 of Hongsheng Hu, *Reflection
Representations of Coxeter Groups and Homology of Coxeter Graphs* (`arXiv:2306.12846`).

We establish:
* the one-dimensional invariant lines and quotients `varrhoZFourSub`, `varrhoRTSub`,
  `varrhoTRSub`, and `varrhoExoticSub` inside `varrhoZ 4`, `varrhoRT`, `varrhoTR`, and
  `varrhoExotic`;
* `IsIndecomposableRep`, Schur's lemma (`IsOfRealType`) for `varrhoXY`, `varrhoRT`, `varrhoTR`,
  `varrhoZ`, and `varrhoExotic`, and scalar-endomorphism corollaries;
* `infDihedral_indecomposable_finrank_le_two`, classifying all one- and two-dimensional
  indecomposable complex representations of `DihedralGroup 0`.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2306_12846

/-! ### Subrepresentation and Quotient Structure of Distinguished Models -/

private noncomputable def subrepEquivOneDim
    {ρ : Representation ℂ (DihedralGroup 0) (Fin 2 → ℂ)}
    {σ : Representation ℂ (DihedralGroup 0) ℂ} (S : Subrepresentation ρ)
    (u : Fin 2 → ℂ) (hu0 : u ≠ 0) (hspan : S.toSubmodule = Submodule.span ℂ {u})
    (h0 : ρ (.sr 0) u = σ (.sr 0) 1 • u) (h1 : ρ (.sr 1) u = σ (.sr 1) 1 • u) :
    S.toRepresentation.Equiv σ := by
  let φ : ℂ →ₗ[ℂ] (Fin 2 → ℂ) := LinearMap.toSpanSingleton ℂ (Fin 2 → ℂ) u
  have hinj : Function.Injective φ := fun a b hab =>
    smul_left_injective ℂ hu0 (by simpa [φ] using hab)
  have hrange : LinearMap.range φ = S.toSubmodule := by
    rw [hspan]; ext x; simp [φ, LinearMap.mem_range, Submodule.mem_span_singleton, eq_comm]
  have hmul_eq : ∀ (g : DihedralGroup 0) (a : ℂ), σ g a = a * σ g 1 := fun g a => by
    calc σ g a = σ g (a • (1 : ℂ)) := by simp
      _ = a • σ g 1 := map_smul _ _ _
      _ = a * σ g 1 := smul_eq_mul _ _
  have hint : ∀ g, φ ∘ₗ σ g = ρ g ∘ₗ φ := isIntertwiningMap_of_sr_zero_sr_one φ
    (LinearMap.ext fun a => by
      simp only [φ, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply]
      rw [hmul_eq, map_smul, h0, smul_smul, mul_comm])
    (LinearMap.ext fun a => by
      simp only [φ, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply]
      rw [hmul_eq, map_smul, h1, smul_smul, mul_comm])
  exact (Representation.IntertwiningMap.equivOfRange ⟨φ, hint⟩ hinj hrange).symm

private noncomputable def quotientEquivOneDim
    {ρ : Representation ℂ (DihedralGroup 0) (Fin 2 → ℂ)}
    {σ : Representation ℂ (DihedralGroup 0) ℂ} (S : Subrepresentation ρ)
    (f : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) (hker : LinearMap.ker f = S.toSubmodule)
    (hsurj : Function.Surjective f)
    (h0 : ∀ v, f (ρ (.sr 0) v) = σ (.sr 0) (f v))
    (h1 : ∀ v, f (ρ (.sr 1) v) = σ (.sr 1) (f v)) :
    S.quotient.Equiv σ := by
  let e : ((Fin 2 → ℂ) ⧸ S.toSubmodule) ≃ₗ[ℂ] ℂ :=
    (Submodule.quotEquivOfEq S.toSubmodule (LinearMap.ker f) hker.symm).trans
      (f.quotKerEquivOfSurjective hsurj)
  have he_mk : ∀ v : Fin 2 → ℂ, e ⟦v⟧ = f v := fun _ => rfl
  refine Representation.Equiv.mk e (isIntertwiningMap_of_sr_zero_sr_one e.toLinearMap ?_ ?_)
  · refine LinearMap.ext fun x => ?_; obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change e (S.quotient (.sr 0) ⟦v⟧) = σ (.sr 0) (e ⟦v⟧)
    rw [Subrepresentation.quotient_apply_mk, he_mk, he_mk, h0]
  · refine LinearMap.ext fun x => ?_; obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change e (S.quotient (.sr 1) ⟦v⟧) = σ (.sr 1) (e ⟦v⟧)
    rw [Subrepresentation.quotient_apply_mk, he_mk, he_mk, h1]

private lemma varrhoZ_four_eq : varrhoZ 4 = varrhoXY 2 2 := by
  have h4 : canonicalSqrt (4 : ℂ) = 2 := by
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, canonicalSqrt_of_nonneg (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [varrhoZ_def, h4]

/-- The invariant line spanned by `![1, 1]` inside `varrhoZ 4`. -/
noncomputable def varrhoZFourSub : Subrepresentation (varrhoZ 4) :=
  spanSingletonSubrep ![1, 1] (ε₀ := 1) (ε₁ := 1)
    (by rw [varrhoZ_four_eq, varrhoXY_sr_zero_apply]; refine funext_fin_two ?_ ?_ <;> norm_num)
    (by rw [varrhoZ_four_eq, varrhoXY_sr_one_apply]; refine funext_fin_two ?_ ?_ <;> norm_num)

theorem varrhoZFourSub_toSubmodule :
    varrhoZFourSub.toSubmodule = Submodule.span ℂ {![1, 1]} :=
  spanSingletonSubrep_toSubmodule _ _ _

theorem varrhoZFourSub_equiv_triv :
    Nonempty (varrhoZFourSub.toRepresentation.Equiv trivRepInf) :=
  ⟨subrepEquivOneDim varrhoZFourSub ![1, 1] (fun h => by simpa using congrFun h 0)
    varrhoZFourSub_toSubmodule
    (by rw [varrhoZ_four_eq, varrhoXY_sr_zero_apply]; refine funext_fin_two ?_ ?_ <;> norm_num)
    (by rw [varrhoZ_four_eq, varrhoXY_sr_one_apply]; refine funext_fin_two ?_ ?_ <;> norm_num)⟩

theorem varrhoZFourSub_quotient_equiv_sign :
    Nonempty (varrhoZFourSub.quotient.Equiv signRepInf) := by
  let f : (Fin 2 → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun v => v 0 - v 1
      map_add' := fun u v => by simp; ring
      map_smul' := fun c v => by simp; ring }
  refine ⟨quotientEquivOneDim varrhoZFourSub f ?_ (fun c => ⟨![c, 0], by simp [f]⟩) ?_ ?_⟩
  · ext v
    rw [LinearMap.mem_ker, varrhoZFourSub_toSubmodule, Submodule.mem_span_singleton]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, f, sub_eq_zero]
    exact ⟨fun hv => ⟨v 1, funext_fin_two (by simp [hv]) (by simp)⟩, by rintro ⟨a, rfl⟩; simp⟩
  · intro v; simp only [f, LinearMap.coe_mk, AddHom.coe_mk]; rw [varrhoZ_four_eq,
      varrhoXY_sr_zero_apply]; simp; ring
  · intro v; simp only [f, LinearMap.coe_mk, AddHom.coe_mk]; rw [varrhoZ_four_eq,
      varrhoXY_sr_one_apply]; simp; ring

/-- The invariant line spanned by `Pi.single 0 1` inside `varrhoRT`. -/
def varrhoRTSub : Subrepresentation varrhoRT :=
  spanSingletonSubrep (Pi.single 0 1) (ε₀ := -1) (ε₁ := 1)
    (by rw [varrhoRT_def, varrhoXY_sr_zero_single_zero, neg_one_smul])
    (by rw [varrhoRT_def, varrhoXY_sr_one_single_zero, zero_smul, add_zero, one_smul])

theorem varrhoRTSub_toSubmodule :
    varrhoRTSub.toSubmodule = Submodule.span ℂ {Pi.single 0 1} :=
  spanSingletonSubrep_toSubmodule _ _ _

theorem varrhoRTSub_equiv_signLeft :
    Nonempty (varrhoRTSub.toRepresentation.Equiv signLeftRepInf) :=
  ⟨subrepEquivOneDim varrhoRTSub (Pi.single 0 1) (single_fin_two_ne_zero 0)
    varrhoRTSub_toSubmodule
    (by rw [varrhoRT_def, varrhoXY_sr_zero_single_zero]; simp)
    (by rw [varrhoRT_def, varrhoXY_sr_one_single_zero]; simp)⟩

theorem varrhoRTSub_quotient_equiv_signRight :
    Nonempty (varrhoRTSub.quotient.Equiv signRightRepInf) := by
  let f : (Fin 2 → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj 1
  refine ⟨quotientEquivOneDim varrhoRTSub f ?_ (fun c => ⟨![0, c], by simp [f]⟩) ?_ ?_⟩
  · ext v
    rw [LinearMap.mem_ker, varrhoRTSub_toSubmodule, Submodule.mem_span_singleton]
    simp only [LinearMap.proj_apply, f]
    exact ⟨fun hv => ⟨v 0, funext_fin_two (by simp) (by simp [hv])⟩, by rintro ⟨a, rfl⟩; simp⟩
  · intro v; simp only [f, LinearMap.proj_apply]; rw [varrhoRT_def, varrhoXY_sr_zero_apply]; simp
  · intro v; simp only [f, LinearMap.proj_apply]; rw [varrhoRT_def, varrhoXY_sr_one_apply]; simp

/-- The invariant line spanned by `Pi.single 1 1` inside `varrhoTR`. -/
def varrhoTRSub : Subrepresentation varrhoTR :=
  spanSingletonSubrep (Pi.single 1 1) (ε₀ := 1) (ε₁ := -1)
    (by rw [varrhoTR_def, varrhoXY_sr_zero_single_one, zero_smul, zero_add, one_smul])
    (by rw [varrhoTR_def, varrhoXY_sr_one_single_one, neg_one_smul])

theorem varrhoTRSub_toSubmodule :
    varrhoTRSub.toSubmodule = Submodule.span ℂ {Pi.single 1 1} :=
  spanSingletonSubrep_toSubmodule _ _ _

theorem varrhoTRSub_equiv_signRight :
    Nonempty (varrhoTRSub.toRepresentation.Equiv signRightRepInf) :=
  ⟨subrepEquivOneDim varrhoTRSub (Pi.single 1 1) (single_fin_two_ne_zero 1)
    varrhoTRSub_toSubmodule
    (by rw [varrhoTR_def, varrhoXY_sr_zero_single_one]; simp)
    (by rw [varrhoTR_def, varrhoXY_sr_one_single_one]; simp)⟩

theorem varrhoTRSub_quotient_equiv_signLeft :
    Nonempty (varrhoTRSub.quotient.Equiv signLeftRepInf) := by
  let f : (Fin 2 → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj 0
  refine ⟨quotientEquivOneDim varrhoTRSub f ?_ (fun c => ⟨![c, 0], by simp [f]⟩) ?_ ?_⟩
  · ext v
    rw [LinearMap.mem_ker, varrhoTRSub_toSubmodule, Submodule.mem_span_singleton]
    simp only [LinearMap.proj_apply, f]
    exact ⟨fun hv => ⟨v 1, funext_fin_two (by simp [hv]) (by simp)⟩, by rintro ⟨a, rfl⟩; simp⟩
  · intro v; simp only [f, LinearMap.proj_apply]; rw [varrhoTR_def, varrhoXY_sr_zero_apply]; simp
  · intro v; simp only [f, LinearMap.proj_apply]; rw [varrhoTR_def, varrhoXY_sr_one_apply]; simp

/-- The invariant line spanned by `Pi.single 0 1` inside `varrhoExotic`. -/
def varrhoExoticSub : Subrepresentation varrhoExotic :=
  spanSingletonSubrep (Pi.single 0 1) (ε₀ := -1) (ε₁ := -1)
    (by rw [varrhoExotic_sr_zero_apply]; refine funext_fin_two ?_ ?_ <;> simp)
    (by rw [varrhoExotic_sr_one_apply]; refine funext_fin_two ?_ ?_ <;> simp)

theorem varrhoExoticSub_toSubmodule :
    varrhoExoticSub.toSubmodule = Submodule.span ℂ {Pi.single 0 1} :=
  spanSingletonSubrep_toSubmodule _ _ _

theorem varrhoExoticSub_equiv_sign :
    Nonempty (varrhoExoticSub.toRepresentation.Equiv signRepInf) :=
  ⟨subrepEquivOneDim varrhoExoticSub (Pi.single 0 1) (single_fin_two_ne_zero 0)
    varrhoExoticSub_toSubmodule
    (by rw [varrhoExotic_sr_zero_apply]; refine funext_fin_two ?_ ?_ <;> simp)
    (by rw [varrhoExotic_sr_one_apply]; refine funext_fin_two ?_ ?_ <;> simp)⟩

theorem varrhoExoticSub_quotient_equiv_triv :
    Nonempty (varrhoExoticSub.quotient.Equiv trivRepInf) := by
  let f : (Fin 2 → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj 1
  refine ⟨quotientEquivOneDim varrhoExoticSub f ?_ (fun c => ⟨![0, c], by simp [f]⟩) ?_ ?_⟩
  · ext v
    rw [LinearMap.mem_ker, varrhoExoticSub_toSubmodule, Submodule.mem_span_singleton]
    simp only [LinearMap.proj_apply, f]
    exact ⟨fun hv => ⟨v 0, funext_fin_two (by simp) (by simp [hv])⟩, by rintro ⟨a, rfl⟩; simp⟩
  · intro v; simp only [f, LinearMap.proj_apply]; rw [varrhoExotic_sr_zero_apply]; simp
  · intro v; simp only [f, LinearMap.proj_apply]; rw [varrhoExotic_sr_one_apply]; simp

/-! ### Indecomposability and Schur's Lemma -/

/-- A representation `ρ` is indecomposable if its underlying space is nontrivial and any
complementary pair of subrepresentations has a trivial summand. -/
def IsIndecomposableRep {k G V : Type*} [Semiring k] [Monoid G] [AddCommMonoid V] [Module k V]
    (ρ : Representation k G V) : Prop :=
  Nontrivial V ∧ ∀ U₁ U₂ : Subrepresentation ρ, IsCompl U₁ U₂ → U₁ = ⊥ ∨ U₂ = ⊥

theorem isIndecomposableRep_iff {k G V : Type*} [Semiring k] [Monoid G]
    [AddCommMonoid V] [Module k V] (ρ : Representation k G V) :
    IsIndecomposableRep ρ ↔
      Nontrivial V ∧ ∀ U₁ U₂ : Subrepresentation ρ, IsCompl U₁ U₂ → U₁ = ⊥ ∨ U₂ = ⊥ :=
  Iff.rfl

theorem isIndecomposableRep_of_isIrreducible {k G V : Type*} [Field k] [Monoid G]
    [AddCommGroup V] [Module k V] {ρ : Representation k G V} (hρ : ρ.IsIrreducible) :
    IsIndecomposableRep ρ := by
  refine ⟨hρ.nontrivial, fun U₁ U₂ hU => ?_⟩
  rcases hρ.eq_bot_or_eq_top U₁ with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (eq_bot_of_top_isCompl hU)

theorem isIndecomposableRep_of_isOfRealType {k G V : Type*} [Field k] [Monoid G]
    [AddCommGroup V] [Module k V] {ρ : Representation k G V} (hρ : ρ.IsOfRealType) :
    IsIndecomposableRep ρ := by
  refine ⟨hρ.nontrivial, fun U₁ U₂ hU => ?_⟩
  by_contra hne; push Not at hne
  have hc : IsCompl U₁.toSubmodule U₂.toSubmodule := Subrepresentation.isCompl_toSubmodule.mpr hU
  let P : Module.End k V := LinearMap.ofIsCompl hc U₁.toSubmodule.subtype 0
  have hPmem : P ∈ ρ.endSubalgebra := by
    rw [Representation.mem_endSubalgebra_iff_apply]; intro g v
    obtain ⟨u₁, u₂, rfl, -⟩ := Submodule.existsUnique_add_of_isCompl hc v
    have h1 : ρ g (u₁ : V) ∈ U₁.toSubmodule := U₁.apply_mem_toSubmodule g u₁.2
    have h2 : ρ g (u₂ : V) ∈ U₂.toSubmodule := U₂.apply_mem_toSubmodule g u₂.2
    calc P (ρ g ((u₁ : V) + (u₂ : V)))
        = P (ρ g (u₁ : V)) + P (ρ g (u₂ : V)) := by rw [map_add, map_add]
      _ = ρ g (u₁ : V) + 0 := by
          rw [LinearMap.ofIsCompl_apply_left hc (⟨ρ g (u₁ : V), h1⟩ : U₁.toSubmodule),
            LinearMap.ofIsCompl_apply_right hc (⟨ρ g (u₂ : V), h2⟩ : U₂.toSubmodule)]; rfl
      _ = ρ g (P ((u₁ : V) + (u₂ : V))) := by
          rw [add_zero, map_add, LinearMap.ofIsCompl_apply_left hc u₁,
            LinearMap.ofIsCompl_apply_right hc u₂]; simp
  obtain ⟨c, hc_eq⟩ := hρ.exists_smul_eq ⟨P, hPmem⟩
  obtain ⟨v₁, hv1U, hv10⟩ := (Submodule.ne_bot_iff U₁.toSubmodule).mp
    (fun h => hne.1 (Subrepresentation.toSubmodule_injective h))
  obtain ⟨v₂, hv2U, hv20⟩ := (Submodule.ne_bot_iff U₂.toSubmodule).mp
    (fun h => hne.2 (Subrepresentation.toSubmodule_injective h))
  have hc1 : c • v₁ = v₁ := by
    rw [← hc_eq v₁]; exact LinearMap.ofIsCompl_apply_left hc ⟨v₁, hv1U⟩
  have hc0 : c • v₂ = 0 := by
    rw [← hc_eq v₂]; exact LinearMap.ofIsCompl_apply_right hc ⟨v₂, hv2U⟩
  exact one_ne_zero ((smul_left_injective k hv10 (by simpa using hc1)).symm.trans
    ((smul_eq_zero.mp hc0).resolve_right hv20))

/-- Schur's lemma for `varrhoXY x y` when `x ≠ 0 ∨ y ≠ 0`: every equivariant endomorphism is a
scalar multiple of the identity (`IsOfRealType`). -/
theorem isOfRealType_varrhoXY {x y : ℂ} (hxy : x ≠ 0 ∨ y ≠ 0) :
    (varrhoXY x y).IsOfRealType := by
  rw [Representation.isOfRealType_iff]
  refine ⟨inferInstance, fun f => ?_⟩
  set P : Matrix (Fin 2) (Fin 2) ℂ := LinearMap.toMatrix' f.1
  have hP_r : P * varrhoXYMatR x = varrhoXYMatR x * P := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix', ← varrhoXY_sr_zero x y]
    exact Representation.mem_endSubalgebra_iff.mp f.2 (.sr 0)
  have hP_t : P * varrhoXYMatT y = varrhoXYMatT y * P := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix', ← varrhoXY_sr_one x y]
    exact Representation.mem_endSubalgebra_iff.mp f.2 (.sr 1)
  have hr10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hP_r
  have hr01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hP_r
  have ht01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hP_t
  have ht10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hP_t
  simp only [Matrix.mul_apply, Fin.sum_univ_two, varrhoXYMatR_zero_zero,
    varrhoXYMatR_zero_one, varrhoXYMatR_one_zero, varrhoXYMatR_one_one,
    varrhoXYMatT_zero_zero, varrhoXYMatT_zero_one, varrhoXYMatT_one_zero,
    varrhoXYMatT_one_one] at hr10 hr01 ht01 ht10
  have hc : P 1 0 = 0 := by linear_combination -hr10 / 2
  have hb : P 0 1 = 0 := by linear_combination -ht01 / 2
  have hxd : x * (P 1 1 - P 0 0) = 0 := by linear_combination -hr01 + 2 * hb
  have hyd : y * (P 1 1 - P 0 0) = 0 := by linear_combination ht10 - 2 * hc
  have hda : P 1 1 = P 0 0 := by
    rcases hxy with hx | hy
    · exact sub_eq_zero.mp ((mul_eq_zero.mp hxd).resolve_left hx)
    · exact sub_eq_zero.mp ((mul_eq_zero.mp hyd).resolve_left hy)
  refine ⟨P 0 0, Subtype.ext (LinearMap.toMatrix'.injective ?_)⟩
  rw [show ((algebraMap ℂ (varrhoXY x y).endSubalgebra (P 0 0) : Module.End ℂ (Fin 2 → ℂ))) =
    P 0 0 • LinearMap.id by ext v i; simp, map_smul, LinearMap.toMatrix'_id]
  refine matrix_fin_two_ext ?_ ?_ ?_ ?_ <;> simp [P, hb, hc, hda]

theorem isOfRealType_varrhoRT : varrhoRT.IsOfRealType :=
  isOfRealType_varrhoXY (Or.inl one_ne_zero)

theorem isOfRealType_varrhoTR : varrhoTR.IsOfRealType :=
  isOfRealType_varrhoXY (Or.inr one_ne_zero)

theorem isOfRealType_varrhoZ {z : ℂ} (hz : z ≠ 0) : (varrhoZ z).IsOfRealType :=
  isOfRealType_varrhoXY (Or.inl ((canonicalSqrt_ne_zero_iff z).mpr hz))

theorem isOfRealType_varrhoExotic : varrhoExotic.IsOfRealType := by
  rw [Representation.isOfRealType_iff]
  refine ⟨inferInstance, fun f => ?_⟩
  set P : Matrix (Fin 2) (Fin 2) ℂ := LinearMap.toMatrix' f.1
  have hP_r : P * varrhoExoticMatR = varrhoExoticMatR * P := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix', ← varrhoExotic_sr_zero]
    exact Representation.mem_endSubalgebra_iff.mp f.2 (.sr 0)
  have hP_t : P * varrhoExoticMatT = varrhoExoticMatT * P := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix', ← varrhoExotic_sr_one]
    exact Representation.mem_endSubalgebra_iff.mp f.2 (.sr 1)
  have hr01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hP_r
  have hr10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hP_r
  have ht01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hP_t
  simp only [Matrix.mul_apply, Fin.sum_univ_two, varrhoExoticMatR_zero_zero,
    varrhoExoticMatR_zero_one, varrhoExoticMatR_one_zero, varrhoExoticMatR_one_one,
    varrhoExoticMatT_zero_zero, varrhoExoticMatT_zero_one,
    varrhoExoticMatT_one_one] at hr01 hr10 ht01
  have hb : P 0 1 = 0 := by linear_combination hr01 / 2
  have hc : P 1 0 = 0 := by linear_combination -hr10 / 2
  have hda : P 1 1 = P 0 0 := by linear_combination -ht01 + 2 * hb
  refine ⟨P 0 0, Subtype.ext (LinearMap.toMatrix'.injective ?_)⟩
  rw [show ((algebraMap ℂ varrhoExotic.endSubalgebra (P 0 0) : Module.End ℂ (Fin 2 → ℂ))) =
    P 0 0 • LinearMap.id by ext v i; simp, map_smul, LinearMap.toMatrix'_id]
  refine matrix_fin_two_ext ?_ ?_ ?_ ?_ <;> simp [P, hb, hc, hda]

theorem endSubalgebra_varrhoRT_eq_scalar (f : varrhoRT.endSubalgebra) :
    ∃ c : ℂ, (f : Module.End ℂ (Fin 2 → ℂ)) = c • LinearMap.id := by
  obtain ⟨c, hc⟩ := isOfRealType_varrhoRT.exists_smul_eq f
  exact ⟨c, LinearMap.ext fun v => by simpa using hc v⟩

theorem endSubalgebra_varrhoTR_eq_scalar (f : varrhoTR.endSubalgebra) :
    ∃ c : ℂ, (f : Module.End ℂ (Fin 2 → ℂ)) = c • LinearMap.id := by
  obtain ⟨c, hc⟩ := isOfRealType_varrhoTR.exists_smul_eq f
  exact ⟨c, LinearMap.ext fun v => by simpa using hc v⟩

theorem endSubalgebra_varrhoZ_eq_scalar {z : ℂ} (hz : z ≠ 0)
    (f : (varrhoZ z).endSubalgebra) :
    ∃ c : ℂ, (f : Module.End ℂ (Fin 2 → ℂ)) = c • LinearMap.id := by
  obtain ⟨c, hc⟩ := (isOfRealType_varrhoZ hz).exists_smul_eq f
  exact ⟨c, LinearMap.ext fun v => by simpa using hc v⟩

theorem isIndecomposableRep_varrhoRT : IsIndecomposableRep varrhoRT :=
  isIndecomposableRep_of_isOfRealType isOfRealType_varrhoRT

theorem isIndecomposableRep_varrhoTR : IsIndecomposableRep varrhoTR :=
  isIndecomposableRep_of_isOfRealType isOfRealType_varrhoTR

theorem isIndecomposableRep_varrhoExotic : IsIndecomposableRep varrhoExotic :=
  isIndecomposableRep_of_isOfRealType isOfRealType_varrhoExotic

theorem isIndecomposableRep_varrhoZ {z : ℂ} (hz : z ≠ 0) : IsIndecomposableRep (varrhoZ z) :=
  isIndecomposableRep_of_isOfRealType (isOfRealType_varrhoZ hz)

/-! ### Classification of 1D and 2D Indecomposable Representations -/

private def equiv_oneDim_of_generators {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (DihedralGroup 0) V} {σ : Representation ℂ (DihedralGroup 0) ℂ}
    (e : V ≃ₗ[ℂ] ℂ) (h0 : ∀ v, e (ρ (.sr 0) v) = σ (.sr 0) (e v))
    (h1 : ∀ v, e (ρ (.sr 1) v) = σ (.sr 1) (e v)) : ρ.Equiv σ :=
  Representation.Equiv.mk e (isIntertwiningMap_of_sr_zero_sr_one e.toLinearMap
    (LinearMap.ext h0) (LinearMap.ext h1))

private noncomputable def equiv_finTwo_of_basis {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (DihedralGroup 0) V}
    {σ : Representation ℂ (DihedralGroup 0) (Fin 2 → ℂ)}
    (b : Module.Basis (Fin 2) ℂ V)
    (h00 : b.equivFun (ρ (.sr 0) (b 0)) = σ (.sr 0) (Pi.single 0 1))
    (h01 : b.equivFun (ρ (.sr 0) (b 1)) = σ (.sr 0) (Pi.single 1 1))
    (h10 : b.equivFun (ρ (.sr 1) (b 0)) = σ (.sr 1) (Pi.single 0 1))
    (h11 : b.equivFun (ρ (.sr 1) (b 1)) = σ (.sr 1) (Pi.single 1 1)) : ρ.Equiv σ := by
  have hbi : ∀ i : Fin 2, b.equivFun (b i) = Pi.single i 1 := fun i =>
    funext_fin_two (by fin_cases i <;> simp) (by fin_cases i <;> simp)
  refine Representation.Equiv.mk b.equivFun (isIntertwiningMap_of_sr_zero_sr_one _ ?_ ?_)
  · refine b.ext fun i => ?_; fin_cases i
    · simpa [LinearMap.comp_apply, hbi 0] using h00
    · simpa [LinearMap.comp_apply, hbi 1] using h01
  · refine b.ext fun i => ?_; fin_cases i
    · simpa [LinearMap.comp_apply, hbi 0] using h10
    · simpa [LinearMap.comp_apply, hbi 1] using h11

private lemma isCompl_ker_involution {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A : Module.End ℂ V) (hA : A * A = 1) :
    IsCompl (LinearMap.ker (A - 1)) (LinearMap.ker (A + 1)) := by
  have hAA : ∀ v : V, A (A v) = v := fun v => by
    rw [← mul_apply_eq_comp, hA, one_apply_eq_self]
  refine ⟨Submodule.disjoint_def.mpr fun v hv1 hv2 => ?_,
    codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr fun v => ?_)⟩
  · rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at hv1
    rw [LinearMap.mem_ker, LinearMap.add_apply, one_apply_eq_self, add_eq_zero_iff_eq_neg] at hv2
    have h2v : (2 : ℂ) • v = 0 := by
      rw [two_smul]; nth_rw 1 [hv1.symm.trans hv2]; exact neg_add_cancel v
    exact (smul_eq_zero.mp h2v).resolve_left two_ne_zero
  · refine Submodule.mem_sup.mpr ⟨(2 : ℂ)⁻¹ • (v + A v), ?_, (2 : ℂ)⁻¹ • (v - A v), ?_, ?_⟩
    · rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, map_smul, map_add, hAA,
        add_comm, sub_self]
    · rw [LinearMap.mem_ker, LinearMap.add_apply, one_apply_eq_self, map_smul, map_sub, hAA]
      module
    · module

private lemma not_isIndecomposableRep_of_eigenvector_basis {V : Type*} [AddCommGroup V]
    [Module ℂ V] {ρ : Representation ℂ (DihedralGroup 0) V} (hρ : IsIndecomposableRep ρ)
    {u₀ u₁ : V} (hu₀ : u₀ ≠ 0) (hu₁ : u₁ ≠ 0)
    (hli : LinearIndependent ℂ ![u₀, u₁]) (hspan : ∀ v : V, ∃ a b : ℂ, v = a • u₀ + b • u₁)
    {ε₀₀ ε₀₁ ε₁₀ ε₁₁ : ℂ}
    (h00 : ρ (.sr 0) u₀ = ε₀₀ • u₀) (h01 : ρ (.sr 0) u₁ = ε₀₁ • u₁)
    (h10 : ρ (.sr 1) u₀ = ε₁₀ • u₀) (h11 : ρ (.sr 1) u₁ = ε₁₁ • u₁) : False := by
  let U₁ := spanSingletonSubrep u₀ h00 h10
  let U₂ := spanSingletonSubrep u₁ h01 h11
  have hU₁ : U₁.toSubmodule = Submodule.span ℂ {u₀} := spanSingletonSubrep_toSubmodule _ _ _
  have hU₂ : U₂.toSubmodule = Submodule.span ℂ {u₁} := spanSingletonSubrep_toSubmodule _ _ _
  have hcompl : IsCompl U₁ U₂ := by
    rw [← Subrepresentation.isCompl_toSubmodule]
    refine ⟨Submodule.disjoint_def.mpr fun v hv1 hv2 => ?_,
      codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr fun v => ?_)⟩
    · rw [hU₁, Submodule.mem_span_singleton] at hv1
      rw [hU₂, Submodule.mem_span_singleton] at hv2
      obtain ⟨a, ha⟩ := hv1
      obtain ⟨b, hb⟩ := hv2
      have hli' := Fintype.linearIndependent_iff.mp hli ![a, -b]
        (by simpa [Fin.sum_univ_two] using
          (show a • u₀ + (-b) • u₁ = 0 by rw [neg_smul, ha, hb, add_neg_cancel]))
      have ha0 : a = 0 := by simpa using hli' 0
      rw [← ha, ha0, zero_smul]
    · obtain ⟨a, b, rfl⟩ := hspan v
      refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
      · rw [hU₁]; exact Submodule.smul_mem _ a (Submodule.subset_span rfl)
      · rw [hU₂]; exact Submodule.smul_mem _ b (Submodule.subset_span rfl)
  rcases hρ.2 U₁ U₂ hcompl with h1 | h2
  · have hm : u₀ ∈ U₁.toSubmodule := by rw [hU₁]; exact Submodule.subset_span rfl
    rw [h1, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hm; exact hu₀ hm
  · have hm : u₁ ∈ U₂.toSubmodule := by rw [hU₂]; exact Submodule.subset_span rfl
    rw [h2, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hm; exact hu₁ hm

private lemma sr_zero_or_sr_one_not_scalar {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (DihedralGroup 0) V} (hρ : IsIndecomposableRep ρ)
    (hdim : Module.finrank ℂ V = 2) :
    (ρ (.sr 0) ≠ 1 ∧ ρ (.sr 0) ≠ -1) ∧ (ρ (.sr 1) ≠ 1 ∧ ρ (.sr 1) ≠ -1) := by
  have : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by omega)
  have hnot_both : ¬ (ρ (.sr 0) = 1 ∨ ρ (.sr 0) = -1) ∨
      ¬ (ρ (.sr 1) = 1 ∨ ρ (.sr 1) = -1) := by
    by_contra hboth; push Not at hboth
    let b := Module.finBasisOfFinrankEq ℂ V hdim
    have hli : LinearIndependent ℂ ![b 0, b 1] := by
      convert b.linearIndependent; exact funext_fin_two rfl rfl
    have hsp : ∀ v : V, ∃ c d : ℂ, v = c • b 0 + d • b 1 := fun v =>
      ⟨b.repr v 0, b.repr v 1, by
        have hv := b.sum_repr v; rw [Fin.sum_univ_two] at hv; exact hv.symm⟩
    have hfail : ∀ {c₀ c₁ : ℂ}, ρ (.sr 0) = c₀ • 1 → ρ (.sr 1) = c₁ • 1 → False :=
      fun {c₀ c₁} h0 h1 =>
        not_isIndecomposableRep_of_eigenvector_basis hρ (b.ne_zero 0) (b.ne_zero 1) hli hsp
          (ε₀₀ := c₀) (ε₀₁ := c₀) (ε₁₀ := c₁) (ε₁₁ := c₁)
          (by simp [h0]) (by simp [h0]) (by simp [h1]) (by simp [h1])
    rcases hboth.1 with h0 | h0 <;> rcases hboth.2 with h1 | h1
    · exact hfail (c₀ := 1) (c₁ := 1) (by rw [h0, one_smul]) (by rw [h1, one_smul])
    · exact hfail (c₀ := 1) (c₁ := -1) (by rw [h0, one_smul]) (by rw [h1, neg_one_smul])
    · exact hfail (c₀ := -1) (c₁ := 1) (by rw [h0, neg_one_smul]) (by rw [h1, one_smul])
    · exact hfail (c₀ := -1) (c₁ := -1) (by rw [h0, neg_one_smul]) (by rw [h1, neg_one_smul])
  have step : ∀ g₁ g₂ : DihedralGroup 0,
      ((g₁ = .sr 0 ∧ g₂ = .sr 1) ∨ (g₁ = .sr 1 ∧ g₂ = .sr 0)) →
      (ρ g₁ = 1 ∨ ρ g₁ = -1) → (ρ g₂ = 1 ∨ ρ g₂ = -1) := by
    rintro g₁ g₂ hpair hg1
    have hg2sq : ρ g₂ * ρ g₂ = 1 := by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rw [← map_mul, DihedralGroup.sr_mul_self, map_one]
    have hc2 := isCompl_ker_involution (ρ g₂) hg2sq
    let mkSub : ∀ (M : Submodule ℂ V), (∀ v ∈ M, ρ g₂ v ∈ M) → Subrepresentation ρ :=
      fun M hM =>
      { toSubmodule := M
        apply_mem_toSubmodule k x hx :=
          dihedral_closure_induction (fun y => ∀ v ∈ M, ρ y v ∈ M)
            (fun v hv => by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rcases hg1 with h | h <;> simp [h, hv, M.neg_mem]
              · exact hM v hv)
            (fun v hv => by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hM v hv
              · rcases hg1 with h | h <;> simp [h, hv, M.neg_mem])
            (fun v hv => by simpa using hv)
            (fun a₁ a₂ ha1 ha2 v hv => by rw [map_mul, mul_apply_eq_comp]; exact ha1 _ (ha2 v hv))
            k x hx }
    let U₁ := mkSub (LinearMap.ker (ρ g₂ - 1)) fun v hv => by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at hv ⊢
      rw [hv]; exact hv
    let U₂ := mkSub (LinearMap.ker (ρ g₂ + 1)) fun v hv => by
      rw [LinearMap.mem_ker, LinearMap.add_apply, one_apply_eq_self, add_eq_zero_iff_eq_neg]
        at hv ⊢
      rw [hv, map_neg, hv]
    rcases hρ.2 U₁ U₂ ((Subrepresentation.isCompl_toSubmodule).mp hc2) with hbot | hbot
    · have hbot' : LinearMap.ker (ρ g₂ - 1) = ⊥ :=
        (congrArg Subrepresentation.toSubmodule hbot).trans Subrepresentation.toSubmodule_bot
      have htop := eq_top_of_bot_isCompl (hbot' ▸ hc2)
      right; ext v; have hv : v ∈ LinearMap.ker (ρ g₂ + 1) := htop ▸ Submodule.mem_top
      rw [LinearMap.mem_ker, LinearMap.add_apply, one_apply_eq_self, add_eq_zero_iff_eq_neg]
        at hv
      exact hv
    · have hbot' : LinearMap.ker (ρ g₂ + 1) = ⊥ :=
        (congrArg Subrepresentation.toSubmodule hbot).trans Subrepresentation.toSubmodule_bot
      have htop := eq_top_of_isCompl_bot (hbot' ▸ hc2)
      left; ext v; have hv : v ∈ LinearMap.ker (ρ g₂ - 1) := htop ▸ Submodule.mem_top
      rwa [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at hv
  have hs0 : ¬ (ρ (.sr 0) = 1 ∨ ρ (.sr 0) = -1) := fun h => by
    have h1 := step (.sr 0) (.sr 1) (Or.inl ⟨rfl, rfl⟩) h
    rcases hnot_both with hn0 | hn1
    · exact hn0 h
    · exact hn1 h1
  have hs1 : ¬ (ρ (.sr 1) = 1 ∨ ρ (.sr 1) = -1) := fun h =>
    hs0 (step (.sr 1) (.sr 0) (Or.inr ⟨rfl, rfl⟩) h)
  push Not at hs0 hs1; exact ⟨hs0, hs1⟩

private lemma exists_eigenvectors_of_nonscalar_involution {V : Type*} [AddCommGroup V]
    [Module ℂ V] (A : Module.End ℂ V) (hA : A * A = 1) (h1 : A ≠ 1) (hn1 : A ≠ -1) :
    (∃ u ≠ (0 : V), A u = -u) ∧ (∃ w ≠ (0 : V), A w = w) := by
  have hc := isCompl_ker_involution A hA
  have hbot1 : LinearMap.ker (A + 1) ≠ ⊥ := fun hbot => h1 <| by
    have htop := eq_top_of_isCompl_bot (hbot ▸ hc)
    ext v; have hv : v ∈ LinearMap.ker (A - 1) := htop ▸ Submodule.mem_top
    rwa [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at hv
  have hbot2 : LinearMap.ker (A - 1) ≠ ⊥ := fun hbot => hn1 <| by
    have htop := eq_top_of_bot_isCompl (hbot ▸ hc)
    ext v; have hv : v ∈ LinearMap.ker (A + 1) := htop ▸ Submodule.mem_top
    rwa [LinearMap.mem_ker, LinearMap.add_apply, one_apply_eq_self, add_eq_zero_iff_eq_neg] at hv
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).mp hbot1
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).mp hbot2
  rw [LinearMap.mem_ker, LinearMap.add_apply, one_apply_eq_self, add_eq_zero_iff_eq_neg] at hu
  rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at hw
  exact ⟨⟨u, hu0, hu⟩, ⟨w, hw0, hw⟩⟩

private lemma linearIndependent_pair_of_not_mem_span {V : Type*} [AddCommGroup V] [Module ℂ V]
    {u v : V} (hu0 : u ≠ 0) (hv : v ∉ Submodule.span ℂ {u}) : LinearIndependent ℂ ![u, v] := by
  rw [Fintype.linearIndependent_iff]; intro f hf
  have hf' : f 0 • u + f 1 • v = 0 := by simpa [Fin.sum_univ_two] using hf
  have hf1 : f 1 = 0 := by
    by_contra h1; apply hv; rw [Submodule.mem_span_singleton]
    refine ⟨-(f 1)⁻¹ * f 0, ?_⟩
    have := congrArg ((f 1)⁻¹ • ·) hf'
    simp only [smul_add, smul_smul, inv_mul_cancel₀ h1, one_smul, smul_zero] at this
    rw [eq_neg_of_add_eq_zero_right this]; module
  have hf0 : f 0 = 0 := by
    rw [hf1, zero_smul, add_zero] at hf'; exact (smul_eq_zero.mp hf').resolve_right hu0
  intro i; fin_cases i <;> assumption

private lemma fin_two_basis_of_linearIndependent {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (hdim : Module.finrank ℂ V = 2) {u₀ u₁ : V}
    (hli : LinearIndependent ℂ ![u₀, u₁]) :
    ∃ b : Module.Basis (Fin 2) ℂ V, b 0 = u₀ ∧ b 1 = u₁ := by
  have hspan : Submodule.span ℂ (Set.range ![u₀, u₁]) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_fin, hdim]
  let b := Module.Basis.mk hli (le_of_eq hspan.symm)
  exact ⟨b, Module.Basis.mk_apply _ _ 0, Module.Basis.mk_apply _ _ 1⟩

private lemma involution_basis_entry {V : Type*} [AddCommGroup V] [Module ℂ V]
    {T : Module.End ℂ V} (hTT : ∀ v, T (T v) = v) (hTn1 : T ≠ -1)
    (b : Module.Basis (Fin 2) ℂ V) {u w : V} (hb : (b 0 = u ∧ b 1 = w) ∨ (b 0 = w ∧ b 1 = u))
    (hli : LinearIndependent ℂ ![u, w]) (hTu : T u = -u) {a d : ℂ} (hTw : T w = a • u + d • w) :
    d = 1 := by
  have hTTw : w = (a * (d - 1)) • u + (d * d) • w := by
    calc w = T (T w) := (hTT w).symm
      _ = T (a • u + d • w) := by rw [hTw]
      _ = a • (-u) + d • (a • u + d • w) := by rw [map_add, map_smul, map_smul, hTu, hTw]
      _ = (a * (d - 1)) • u + (d * d) • w := by module
  have hcoeff := Fintype.linearIndependent_iff.mp hli ![a * (d - 1), d * d - 1]
    (by simpa [Fin.sum_univ_two] using
      (show (a * (d - 1)) • u + (d * d - 1) • w = 0 by
        rw [sub_smul, one_smul, ← add_sub_assoc, ← hTTw, sub_self]))
  have hd2 : d ^ 2 - 1 = 0 := by simpa [sq] using hcoeff 1
  rcases sq_eq_one_iff.mp (sub_eq_zero.mp hd2) with hd | rfl
  · exact hd
  · exfalso
    have ha2 : a * (-1 - 1) = 0 := by simpa using hcoeff 0
    have ha0 : a = 0 := by linear_combination -ha2 / 2
    apply hTn1; refine b.ext fun i => ?_
    rcases hb with ⟨hb0, hb1⟩ | ⟨hb0, hb1⟩ <;> fin_cases i <;>
      simp [hb0, hb1, hTu, hTw, ha0]

/-- Classification of 1- and 2-dimensional indecomposable representations of `DihedralGroup 0`:
every indecomposable representation of dimension `1` or `2` is equivalent to one of
`trivRepInf`, `signRepInf`, `signLeftRepInf`, `signRightRepInf`, `varrhoRT`, `varrhoTR`,
`varrhoExotic`, or `varrhoZ z` (`z ≠ 0`). -/
theorem infDihedral_indecomposable_finrank_le_two {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (DihedralGroup 0) V) (hρ : IsIndecomposableRep ρ)
    (hdim : Module.finrank ℂ V = 1 ∨ Module.finrank ℂ V = 2) :
    Nonempty (ρ.Equiv trivRepInf) ∨
      Nonempty (ρ.Equiv signRepInf) ∨
      Nonempty (ρ.Equiv signLeftRepInf) ∨
      Nonempty (ρ.Equiv signRightRepInf) ∨
      Nonempty (ρ.Equiv varrhoRT) ∨
      Nonempty (ρ.Equiv varrhoTR) ∨
      Nonempty (ρ.Equiv varrhoExotic) ∨
      ∃ z : ℂ, z ≠ 0 ∧ Nonempty (ρ.Equiv (varrhoZ z)) := by
  rcases hdim with hdim1 | hdim2
  · have : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by omega)
    let b := Module.finBasisOfFinrankEq ℂ V hdim1
    set v₀ := b 0; have hv₀ : v₀ ≠ 0 := b.ne_zero 0
    have hspan : ∀ v : V, ∃ a : ℂ, v = a • v₀ := fun v =>
      ⟨b.repr v 0, by have hv := b.sum_repr v; rw [Fin.sum_univ_one] at hv; exact hv.symm⟩
    obtain ⟨ε₀, hε₀⟩ := hspan (ρ (.sr 0) v₀)
    obtain ⟨ε₁, hε₁⟩ := hspan (ρ (.sr 1) v₀)
    have hsq : ∀ {g : DihedralGroup 0} {ε : ℂ}, g * g = 1 → ρ g v₀ = ε • v₀ → ε = 1 ∨ ε = -1 :=
      fun {g ε} hg hε => sq_eq_one_iff.mp <| by
        have h2 : (ε ^ 2) • v₀ = (1 : ℂ) • v₀ := by
          calc (ε ^ 2) • v₀ = ε • (ε • v₀) := by rw [sq, smul_smul]
            _ = ε • ρ g v₀ := by rw [hε]
            _ = ρ g (ρ g v₀) := by rw [← map_smul, hε]
            _ = (ρ (g * g)) v₀ := by rw [map_mul]; rfl
            _ = (1 : ℂ) • v₀ := by rw [hg, map_one]; simp
        exact smul_left_injective ℂ hv₀ h2
    let e : V ≃ₗ[ℂ] ℂ := b.equivFun.trans (LinearEquiv.funUnique (Fin 1) ℂ ℂ)
    have hev0 : e v₀ = 1 := by change (b.repr (b 0)) 0 = 1; rw [b.repr_self]; simp
    have he0 : ∀ v, e (ρ (.sr 0) v) = ε₀ * e v := fun v => by
      obtain ⟨a, rfl⟩ := hspan v; simp [map_smul, hε₀, hev0]; ring
    have he1 : ∀ v, e (ρ (.sr 1) v) = ε₁ * e v := fun v => by
      obtain ⟨a, rfl⟩ := hspan v; simp [map_smul, hε₁, hev0]; ring
    rcases hsq (DihedralGroup.sr_mul_self 0) hε₀ with rfl | rfl <;>
      rcases hsq (DihedralGroup.sr_mul_self 1) hε₁ with rfl | rfl
    · exact Or.inl ⟨equiv_oneDim_of_generators e
        (fun v => by simpa using he0 v) (fun v => by simpa using he1 v)⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨equiv_oneDim_of_generators e
        (fun v => by simpa using he0 v) (fun v => by simp [he1 v])⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨equiv_oneDim_of_generators e
        (fun v => by simp [he0 v]) (fun v => by simpa using he1 v)⟩))
    · exact Or.inr (Or.inl ⟨equiv_oneDim_of_generators e
        (fun v => by simp [he0 v]) (fun v => by simp [he1 v])⟩)
  · have : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by omega)
    obtain ⟨⟨hs0_1, hs0_n1⟩, ⟨hs1_1, hs1_n1⟩⟩ := sr_zero_or_sr_one_not_scalar hρ hdim2
    have hr_sq : ρ (.sr 0) * ρ (.sr 0) = 1 := by
      rw [← map_mul, DihedralGroup.sr_mul_self, map_one]
    have ht_sq : ρ (.sr 1) * ρ (.sr 1) = 1 := by
      rw [← map_mul, DihedralGroup.sr_mul_self, map_one]
    obtain ⟨⟨βr, hβr0, hRβr⟩, ⟨γr, hγr0, hRγr⟩⟩ :=
      exists_eigenvectors_of_nonscalar_involution (ρ (.sr 0)) hr_sq hs0_1 hs0_n1
    obtain ⟨⟨βt, hβt0, hTβt⟩, -⟩ :=
      exists_eigenvectors_of_nonscalar_involution (ρ (.sr 1)) ht_sq hs1_1 hs1_n1
    have hRR : ∀ v : V, ρ (.sr 0) (ρ (.sr 0) v) = v := fun v => by
      rw [← mul_apply_eq_comp, hr_sq, one_apply_eq_self]
    have hTT : ∀ v : V, ρ (.sr 1) (ρ (.sr 1) v) = v := fun v => by
      rw [← mul_apply_eq_comp, ht_sq, one_apply_eq_self]
    by_cases hprop : βt ∈ Submodule.span ℂ {βr}
    · obtain ⟨k0, hk0⟩ := Submodule.mem_span_singleton.mp hprop
      have hk0_ne : k0 ≠ 0 := fun h0 => hβt0 (by rw [← hk0, h0, zero_smul])
      have hTβr : ρ (.sr 1) βr = -βr := by
        have hk : k0 • ρ (.sr 1) βr = k0 • (-βr) := by
          rw [← map_smul, hk0, hTβt, ← hk0, ← smul_neg]
        exact smul_right_injective V hk0_ne hk
      have hγr_not : γr ∉ Submodule.span ℂ {βr} := by
        rw [Submodule.mem_span_singleton]; rintro ⟨c, hc⟩
        have h1 : ρ (.sr 0) γr = -(c • βr) := by rw [← hc, map_smul, hRβr, smul_neg]
        rw [hRγr, ← hc] at h1
        have hc0 : c = 0 := (smul_eq_zero.mp ((smul_eq_zero.mp (show (2 : ℂ) • (c • βr) = 0 by
          have : c • βr + c • βr = 0 := by nth_rw 1 [h1]; exact neg_add_cancel _
          simpa [two_smul] using this)).resolve_left two_ne_zero)).resolve_right hβr0
        exact hγr0 (by rw [← hc, hc0, zero_smul])
      have hli : LinearIndependent ℂ ![βr, γr] :=
        linearIndependent_pair_of_not_mem_span hβr0 hγr_not
      obtain ⟨b, hb0, hb1⟩ := fin_two_basis_of_linearIndependent hdim2 hli
      have hspan : ∀ v : V, ∃ p q : ℂ, v = p • βr + q • γr := fun v =>
        ⟨b.repr v 0, b.repr v 1, by
          have hv := b.sum_repr v; rw [Fin.sum_univ_two, hb0, hb1] at hv; exact hv.symm⟩
      obtain ⟨a, d, hTγr⟩ := hspan (ρ (.sr 1) γr)
      have hd1 : d = 1 :=
        involution_basis_entry hTT hs1_n1 b (Or.inl ⟨hb0, hb1⟩) hli hTβr hTγr
      have ha_ne : a ≠ 0 := fun ha0 => by
        have hTγr' : ρ (.sr 1) γr = γr := by rw [hTγr, ha0, hd1, zero_smul, zero_add, one_smul]
        exact not_isIndecomposableRep_of_eigenvector_basis hρ hβr0 hγr0 hli hspan
          (by rw [hRβr, neg_one_smul]) (by rw [hRγr, one_smul])
          (by rw [hTβr, neg_one_smul]) (by rw [hTγr', one_smul])
      have hli' : LinearIndependent ℂ ![a • βr, γr] :=
        linearIndependent_pair_of_not_mem_span (smul_ne_zero ha_ne hβr0) fun hmem =>
          hγr_not (by
            obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
            exact Submodule.mem_span_singleton.mpr ⟨c * a, by rw [← hc, smul_smul]⟩)
      obtain ⟨b', hb'0, hb'1⟩ := fin_two_basis_of_linearIndependent hdim2 hli'
      have hb'bi : ∀ i : Fin 2, b'.equivFun (b' i) = Pi.single i 1 := fun i =>
        funext_fin_two (by fin_cases i <;> simp) (by fin_cases i <;> simp)
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨equiv_finTwo_of_basis b' ?_ ?_ ?_ ?_⟩))))))
      · rw [hb'0, map_smul, hRβr, smul_neg, map_neg, ← hb'0, hb'bi 0, varrhoExotic_sr_zero_apply]
        exact funext_fin_two (by simp) (by simp)
      · rw [hb'1, hRγr, ← hb'1, hb'bi 1, varrhoExotic_sr_zero_apply]
        exact funext_fin_two (by simp) (by simp)
      · rw [hb'0, map_smul, hTβr, smul_neg, map_neg, ← hb'0, hb'bi 0, varrhoExotic_sr_one_apply]
        exact funext_fin_two (by simp) (by simp)
      · rw [hb'1, hTγr, hd1, one_smul, map_add, ← hb'0, ← hb'1, hb'bi 0, hb'bi 1,
          varrhoExotic_sr_one_apply]
        exact funext_fin_two (by simp) (by simp)
    · have hli : LinearIndependent ℂ ![βr, βt] :=
        linearIndependent_pair_of_not_mem_span hβr0 hprop
      have hli_swap : LinearIndependent ℂ ![βt, βr] := by
        rw [Fintype.linearIndependent_iff]; intro f hf
        have h' := Fintype.linearIndependent_iff.mp hli ![f 1, f 0]
          (by simpa [Fin.sum_univ_two, add_comm] using hf)
        intro i; fin_cases i
        · simpa using h' 1
        · simpa using h' 0
      obtain ⟨b, hb0, hb1⟩ := fin_two_basis_of_linearIndependent hdim2 hli
      have hspan : ∀ v : V, ∃ p q : ℂ, v = p • βr + q • βt := fun v =>
        ⟨b.repr v 0, b.repr v 1, by
          have hv := b.sum_repr v; rw [Fin.sum_univ_two, hb0, hb1] at hv; exact hv.symm⟩
      obtain ⟨x, c, hRβt⟩ := hspan (ρ (.sr 0) βt)
      obtain ⟨d, y, hTβr⟩ := hspan (ρ (.sr 1) βr)
      have hc1 : c = 1 := involution_basis_entry hRR hs0_n1 b (Or.inl ⟨hb0, hb1⟩) hli hRβr hRβt
      have hd1 : d = 1 := involution_basis_entry hTT hs1_n1 b (Or.inr ⟨hb0, hb1⟩) hli_swap hTβt
        (by rw [hTβr, add_comm])
      have hbi : ∀ i : Fin 2, b.equivFun (b i) = Pi.single i 1 := fun i =>
        funext_fin_two (by fin_cases i <;> simp) (by fin_cases i <;> simp)
      let eXY : ρ.Equiv (varrhoXY x y) := equiv_finTwo_of_basis b
        (by rw [hb0, hRβr, map_neg, ← hb0, hbi 0, varrhoXY_sr_zero_single_zero])
        (by rw [hb1, hRβt, hc1, one_smul, map_add, map_smul, ← hb0, ← hb1, hbi 0, hbi 1,
          varrhoXY_sr_zero_single_one])
        (by rw [hb0, hTβr, hd1, one_smul, map_add, map_smul, ← hb0, ← hb1, hbi 0, hbi 1,
          varrhoXY_sr_one_single_zero])
        (by rw [hb1, hTβt, map_neg, ← hb1, hbi 1, varrhoXY_sr_one_single_one])
      by_cases hx : x = 0 <;> by_cases hy : y = 0
      · exfalso
        exact not_isIndecomposableRep_of_eigenvector_basis hρ hβr0 hβt0 hli hspan
          (by rw [hRβr, neg_one_smul]) (by rw [hRβt, hx, hc1, zero_smul, zero_add, one_smul])
          (by rw [hTβr, hd1, hy, zero_smul, add_zero, one_smul]) (by rw [hTβt, neg_one_smul])
      · subst hx; obtain ⟨e'⟩ := varrhoXY_zero_left_equiv hy
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨eXY.trans e'⟩)))))
      · subst hy; obtain ⟨e'⟩ := varrhoXY_zero_right_equiv hx
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨eXY.trans e'⟩))))
      · set z := x * y
        have hz : z ≠ 0 := mul_ne_zero hx hy
        have hsqrt : canonicalSqrt z ≠ 0 := (canonicalSqrt_ne_zero_iff z).mpr hz
        obtain ⟨e'⟩ := (varrhoXY_equiv_iff hx hy hsqrt hsqrt).mpr
          (by simpa [z, sq] using (canonicalSqrt_sq z).symm)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨z, hz, ⟨eXY.trans e'⟩⟩))))))

end Papers.arxiv_2306_12846
