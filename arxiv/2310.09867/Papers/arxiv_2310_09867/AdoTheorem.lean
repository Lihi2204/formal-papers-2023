module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andoni Zozaya, "A remark on Ado's Theorem
   for principal ideal domains", arXiv:2310.09867, https://arxiv.org/abs/2310.09867. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09867.BurdeBound
public import Papers.arxiv_2310_09867.Embedding
public import Papers.arxiv_2310_09867.Neretin
public import Papers.arxiv_2310_09867.Nilpotent
public import Papers.arxiv_2310_09867.Preliminaries
public import TauCeti.Algebra.Lie.Heisenberg.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.Algebra.Lie.Derivation.Quotient

/-!
# Zassenhaus Extension and Ado's Theorem for Principal Ideal Domains

This module completes the formalization of Andoni Zozaya's *"A remark on Ado's Theorem for
principal ideal domains"* (`arXiv:2310.09867`) under standard Lean axioms, combining the
quantitative nilpotent representation bound (`BurdeBound`, `Nilpotent`), the derivation stability
of weighted enveloping ideals, and the splittable lattice embedding theorem (`Neretin`,
`Embedding`) to establish Zassenhaus's extension proposition and Ado's quantitative representation
degree theorem over principal ideal domains of characteristic zero.

## Main declarations

- `Papers.arxiv_2310_09867.zassenhaus_extension`: for a splittable `R`-Lie lattice
  $\mathfrak{L} = R_n(\mathfrak{L}) \rtimes \mathfrak{S}$ over a principal ideal domain `R`, there
  exists a finite free representation $\Phi \colon \mathfrak{L} \to \mathrm{End}_R(V)$ that is
  injective and nilpotent on $R_n(\mathfrak{L})$ and satisfies
  $\mathrm{rk}_R V \le \eta \cdot 2^{\mathrm{rk}_R R_n(\mathfrak{L})} /
  \sqrt{\mathrm{rk}_R R_n(\mathfrak{L})}$.
- `Papers.arxiv_2310_09867.exists_faithful_nil_rep_of_pid`: every `R`-Lie lattice $\mathfrak{L}$
  over a principal ideal domain `R` of characteristic zero admits a faithful nil-representation
  $\tilde{\Phi} \colon \mathfrak{L} \hookrightarrow \mathrm{End}_R(V)$ (sending every element of
  $R_n(\mathfrak{L})$ to a nilpotent endomorphism) on a finite free `R`-module $V$ of rank at most
  $\mathrm{rk}_R \mathfrak{L} + \eta \cdot 2^{\mathrm{rk}_R \mathfrak{L}} /
  \sqrt{\mathrm{rk}_R \mathfrak{L}}$.
- `Papers.arxiv_2310_09867.exists_hasFaithfulRepOfDegree_le_finrank_add_burdeBound` and
  `Papers.arxiv_2310_09867.ado_theorem_pid`: quantitative Ado representation degree bound
  $\deg \mathfrak{L} \le \mathrm{rk}_R \mathfrak{L} + \eta \cdot 2^{\mathrm{rk}_R \mathfrak{L}} /
  \sqrt{\mathrm{rk}_R \mathfrak{L}}$.
- `Papers.arxiv_2310_09867.heisenberg_int_finrank` and
  `Papers.arxiv_2310_09867.heisenberg_int_ado_bound`: non-vacuity verification on the rank-`3`
  Heisenberg $\mathbb{Z}$-Lie lattice.

## Source correspondence

- `main.tex`, Subsection 3.2 (`\label{prop: splittable}`, lines 328--351): Zassenhaus extension
  representation for splittable Lie lattices.
- `main.tex`, Section 1 (`\label{thm: Ado}`, lines 177--182) and
  Subsection 3.4 (`\label{subsec: Ado}`, lines 492--511): quantitative Ado's theorem for principal
  ideal domains of characteristic zero and the nil-representation property on $R_n(\mathfrak{L})$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_09867

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

/-! ### 1. Zassenhaus extension for splittable Lie lattices -/

section ZassenhausExtension

private def semiDirectSumRep {R K L V : Type*} [CommRing R] [LieRing K] [LieAlgebra R K]
    [LieRing L] [LieAlgebra R L] {ψ : L →ₗ⁅R⁆ LieDerivation R K K}
    [AddCommGroup V] [Module R V]
    (ρK : K →ₗ⁅R⁆ Module.End R V) (ρL : L →ₗ⁅R⁆ Module.End R V)
    (hcompat : ∀ (s : L) (n : K), ρK (ψ s n) = ⁅ρL s, ρK n⁆) :
    (K ⋊⁅ψ⁆ L) →ₗ⁅R⁆ Module.End R V where
  toFun z := ρK z.left + ρL z.right
  map_add' x y := by
    rw [LieAlgebra.SemiDirectSum.add_eq_mk]
    dsimp only
    rw [map_add, map_add]
    abel
  map_smul' r x := by
    rw [LieAlgebra.SemiDirectSum.smul_eq_mk]
    dsimp only
    rw [map_smul, map_smul, smul_add]
    simp only [RingHom.id_apply]
  map_lie' {x y} := by
    rw [LieAlgebra.SemiDirectSum.lie_eq_mk]
    dsimp only
    rw [map_sub, map_add, ρK.map_lie, ρL.map_lie, hcompat x.right y.left,
      hcompat y.right x.left, lie_add, add_lie, add_lie, ← lie_skew (ρL y.right) (ρK x.left)]
    abel

private theorem semiDirectSumRep_inl {R K L V : Type*} [CommRing R] [LieRing K] [LieAlgebra R K]
    [LieRing L] [LieAlgebra R L] {ψ : L →ₗ⁅R⁆ LieDerivation R K K}
    [AddCommGroup V] [Module R V]
    (ρK : K →ₗ⁅R⁆ Module.End R V) (ρL : L →ₗ⁅R⁆ Module.End R V)
    (hcompat : ∀ (s : L) (n : K), ρK (ψ s n) = ⁅ρL s, ρK n⁆) (n : K) :
    semiDirectSumRep ρK ρL hcompat (LieAlgebra.SemiDirectSum.inl ψ n) = ρK n := by
  change ρK n + ρL 0 = ρK n
  rw [map_zero, add_zero]

private noncomputable def weightedPBWDerivationRep {R : Type u} {N : Type v} {ι : Type*}
    [CommRing R] [IsDomain R] [LieRing N] [LieAlgebra R N] [Module.IsTorsionFree R N]
    [LinearOrder ι] (b : Module.Basis ι R N) (w : ι → ℕ)
    (hmem : ∀ k x, x ∈ saturatedLCS₀ R N k ↔ ∀ i, w i ≤ k → b.repr x i = 0)
    (hbracket : ∀ i j k, w k < w i + w j → b.repr ⁅b i, b j⁆ k = 0) (M : ℕ) :
    LieDerivation R N N →ₗ⁅R⁆
      Module.End R (UniversalEnvelopingAlgebra R N ⧸ b.weightedPBWIdeal w hbracket M) where
  toFun D :=
    (TauCeti.derivationQuotientHom R (b.weightedPBWIdeal w hbracket M)
      ⟨TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation R N D,
        envelopingDerivation_mem_stableDerivations_weightedPBWIdeal b w hmem hbracket D M⟩ :
      Module.End R (UniversalEnvelopingAlgebra R N ⧸ b.weightedPBWIdeal w hbracket M))
  map_add' D₁ D₂ := by
    have hadd : TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation R N (D₁ + D₂) =
        TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation R N D₁ +
          TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation R N D₂ := by
      rw [← TauCeti.UniversalEnvelopingAlgebra.envelopingDerivationHom_apply,
        ← TauCeti.UniversalEnvelopingAlgebra.envelopingDerivationHom_apply,
        ← TauCeti.UniversalEnvelopingAlgebra.envelopingDerivationHom_apply, map_add]
    ext q
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [LinearMap.add_apply, TauCeti.derivationQuotientHom_apply_mk,
      TauCeti.derivationQuotientHom_apply_mk, TauCeti.derivationQuotientHom_apply_mk, ← map_add]
    congr 1
    change (TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation R N (D₁ + D₂) :
        Module.End R (UniversalEnvelopingAlgebra R N)) u =
      (TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation R N D₁ :
        Module.End R (UniversalEnvelopingAlgebra R N)) u +
      (TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation R N D₂ :
        Module.End R (UniversalEnvelopingAlgebra R N)) u
    rw [hadd]
    rfl
  map_smul' r D := by
    have hsmul : TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation R N (r • D) =
        r • TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation R N D := by
      rw [← TauCeti.UniversalEnvelopingAlgebra.envelopingDerivationHom_apply,
        ← TauCeti.UniversalEnvelopingAlgebra.envelopingDerivationHom_apply, map_smul]
    ext q
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [RingHom.id_apply, LinearMap.smul_apply, TauCeti.derivationQuotientHom_apply_mk,
      TauCeti.derivationQuotientHom_apply_mk]
    change Ideal.Quotient.mk (b.weightedPBWIdeal w hbracket M)
        ((TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation R N (r • D) :
          Module.End R (UniversalEnvelopingAlgebra R N)) u) =
      r • Ideal.Quotient.mk (b.weightedPBWIdeal w hbracket M)
        ((TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation R N D :
          Module.End R (UniversalEnvelopingAlgebra R N)) u)
    rw [hsmul]
    exact map_smul (Ideal.Quotient.mkₐ R (b.weightedPBWIdeal w hbracket M)) r _
  map_lie' {D₁ D₂} := by
    let J := b.weightedPBWIdeal w hbracket M
    let E : LieDerivation R N N →
        TauCeti.stableDerivations R (J.restrictScalars R) := fun D ↦
      ⟨TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation R N D,
        envelopingDerivation_mem_stableDerivations_weightedPBWIdeal b w hmem hbracket D M⟩
    have hlie : E ⁅D₁, D₂⁆ = ⁅E D₁, E D₂⁆ := by
      apply Subtype.ext
      change TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation R N ⁅D₁, D₂⁆ =
        ⁅TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation R N D₁,
          TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation R N D₂⁆
      rw [← TauCeti.UniversalEnvelopingAlgebra.envelopingDerivationHom_apply,
        ← TauCeti.UniversalEnvelopingAlgebra.envelopingDerivationHom_apply,
        ← TauCeti.UniversalEnvelopingAlgebra.envelopingDerivationHom_apply,
        (TauCeti.UniversalEnvelopingAlgebra.envelopingDerivationHom R N).map_lie]
    have hq := congrArg (TauCeti.derivationQuotientHom R J) hlie
    rw [(TauCeti.derivationQuotientHom R J).map_lie] at hq
    exact congrArg Subtype.val hq

private theorem weightedPBWDerivationRep_comm {R : Type u} {N : Type v} {ι : Type*} [CommRing R]
    [IsDomain R] [LieRing N] [LieAlgebra R N] [Module.IsTorsionFree R N] [LinearOrder ι]
    (b : Module.Basis ι R N) (w : ι → ℕ)
    (hmem : ∀ k x, x ∈ saturatedLCS₀ R N k ↔ ∀ i, w i ≤ k → b.repr x i = 0)
    (hbracket : ∀ i j k, w k < w i + w j → b.repr ⁅b i, b j⁆ k = 0) (M : ℕ)
    (D : LieDerivation R N N) (n : N) :
    b.weightedPBWRepresentation w hbracket M (D n) =
      ⁅weightedPBWDerivationRep b w hmem hbracket M D,
        b.weightedPBWRepresentation w hbracket M n⁆ := by
  let J := b.weightedPBWIdeal w hbracket M
  let Dstar : TauCeti.derivationLieAlgebra R (UniversalEnvelopingAlgebra R N) :=
    TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation R N D
  have hDstar_mem : Dstar ∈ TauCeti.stableDerivations R (J.restrictScalars R) :=
    envelopingDerivation_mem_stableDerivations_weightedPBWIdeal b w hmem hbracket D M
  have hrep : weightedPBWDerivationRep b w hmem hbracket M D =
      (TauCeti.derivationQuotientHom R J ⟨Dstar, hDstar_mem⟩ :
        Module.End R (UniversalEnvelopingAlgebra R N ⧸ J)) := rfl
  rw [hrep]
  ext q
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective q
  dsimp only [J]
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    b.weightedPBWRepresentation_apply_mk w hbracket M (D n) u,
    b.weightedPBWRepresentation_apply_mk w hbracket M n u,
    TauCeti.derivationQuotientHom_apply_mk,
    TauCeti.derivationQuotientHom_apply_mk,
    b.weightedPBWRepresentation_apply_mk w hbracket M n
      ((Dstar : Module.End R (UniversalEnvelopingAlgebra R N)) u),
    ← map_sub]
  congr 1
  dsimp only [Dstar]
  rw [TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation_mul,
    TauCeti.UniversalEnvelopingAlgebra.envelopingDerivation_ι, add_sub_cancel_right]

/-- **Zassenhaus Extension for Splittable Lie Lattices**: if `L` is a splittable `R`-Lie lattice
over a principal ideal domain `R`, there exists a finite free `R`-module `V` and an `R`-Lie
algebra representation `Φ : L →ₗ⁅R⁆ Module.End R V` that is injective and nilpotent on
`TauCeti.LieAlgebra.nilradical R L` and has rank at most
`burdeBound (Module.finrank R (TauCeti.LieAlgebra.nilradical R L))`. -/
theorem zassenhaus_extension (R : Type u) (L : Type v) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [LieRing L] [LieAlgebra R L] [Module.Free R L] [Module.Finite R L]
    (hsplit : IsSplittable R L) :
    ∃ (V : Type (max u v)) (_ : AddCommGroup V) (_ : Module R V)
      (_ : Module.Free R V) (_ : Module.Finite R V) (Φ : L →ₗ⁅R⁆ Module.End R V),
      Function.Injective (Φ.comp (TauCeti.LieAlgebra.nilradical R L).incl) ∧
      (∀ x ∈ TauCeti.LieAlgebra.nilradical R L, IsNilpotent (Φ x)) ∧
      (Module.finrank R V : ℝ) ≤
        burdeBound (Module.finrank R (TauCeti.LieAlgebra.nilradical R L)) := by
  let N := TauCeti.LieAlgebra.nilradical R L
  have : StrongRankCondition R := commRing_strongRankCondition R
  have hN_fg : N.toSubmodule.FG := IsNoetherian.noetherian N.toSubmodule
  have hN_fin : Module.Finite R N := Module.Finite.iff_fg.mpr hN_fg
  have hN_tf : Module.IsTorsionFree R N :=
    Module.IsTorsionFree.of_smul_eq_zero fun r n hrn ↦ by
      have h0 : r • (n : L) = 0 := congrArg Subtype.val hrn
      exact (smul_eq_zero.mp h0).imp_right Subtype.ext
  have hN_free : Module.Free R N := Module.free_of_finite_type_torsion_free'
  have hN_nil : LieRing.IsNilpotent N := TauCeti.LieAlgebra.nilradicalIsNilpotent R L
  rcases subsingleton_or_nontrivial N with hsub | hnt
  · let V := ULift.{v} (Fin 0 → R)
    have hV_rank : Module.finrank R V = 0 := by
      rw [ULift.moduleEquiv.finrank_eq, Module.finrank_fin_fun]
    have hN_rank : Module.finrank R N = 0 := Module.finrank_zero_of_subsingleton
    refine ⟨V, inferInstance, inferInstance, inferInstance, inferInstance, 0, ?_, ?_, ?_⟩
    · intro x y _
      exact Subsingleton.elim x y
    · intro x _
      exact IsNilpotent.zero
    · change (Module.finrank R V : ℝ) ≤ burdeBound (Module.finrank R N)
      rw [hV_rank, hN_rank, Nat.cast_zero, burdeBound_def, pow_zero, mul_one, Nat.cast_zero,
        Real.sqrt_zero, div_zero]
  · let c := nilpotencyClass R N
    obtain ⟨b, w, _, hw_bounds, hmem, hbracket, hw_surj, hw_class⟩ :=
      exists_adapted_basis_nilpotent R N
    let J := b.weightedPBWIdeal w hbracket (c + 1)
    let V := UniversalEnvelopingAlgebra R N ⧸ J
    have hV_free : Module.Free R V := moduleFree_quotient_weightedPBWIdeal b w hbracket (c + 1)
    have hV_fin : Module.Finite R V :=
      b.moduleFinite_quotient_weightedPBWIdeal w hbracket (fun i ↦ (hw_bounds i).1) (c + 1)
    obtain ⟨S, e, he_inl, _⟩ := exists_semiDirectSumEquiv_of_isSplittable hsplit
    let ρN : ↥N →ₗ⁅R⁆ Module.End R V := b.weightedPBWRepresentation w hbracket (c + 1)
    let ρS : ↥S →ₗ⁅R⁆ Module.End R V :=
      (weightedPBWDerivationRep b w hmem hbracket (c + 1)).comp ((LieIdeal.ad N).comp S.incl)
    have hcompat : ∀ (s : S) (n : N),
        ρN (((LieIdeal.ad N).comp S.incl s) n) = ⁅ρS s, ρN n⁆ := fun s n ↦
      weightedPBWDerivationRep_comm b w hmem hbracket (c + 1) ((LieIdeal.ad N).comp S.incl s) n
    let Φ : L →ₗ⁅R⁆ Module.End R V := (semiDirectSumRep ρN ρS hcompat).comp e.symm.toLieHom
    have hΦ_nil : ∀ n : N, Φ (n : L) = ρN n := fun n ↦ by
      change semiDirectSumRep ρN ρS hcompat (e.symm (n : L)) = ρN n
      rw [← he_inl n, e.symm_apply_apply, semiDirectSumRep_inl]
    have hΦ_inj : Function.Injective (Φ.comp N.incl) := by
      have hcomp : Φ.comp N.incl = ρN := LieHom.ext fun n ↦ hΦ_nil n
      rw [hcomp]
      exact b.weightedPBWRepresentation_injective w hbracket (c + 1)
        fun i ↦ Nat.lt_succ_of_le (hw_bounds i).2
    have hΦ_nilp : ∀ x ∈ N, IsNilpotent (Φ x) := by
      intro x hx
      have hpow := b.weightedPBWRepresentation_pow_eq_zero w hbracket
        (fun i ↦ (hw_bounds i).1) (c + 1) ⟨x, hx⟩
      exact ⟨c + 1, by simpa [hΦ_nil ⟨x, hx⟩] using hpow⟩
    refine ⟨V, inferInstance, inferInstance, hV_free, hV_fin, Φ, hΦ_inj, hΦ_nilp, ?_⟩
    exact finrank_quotient_weightedPBWIdeal_le_burdeBound b w hw_bounds hw_surj hw_class hbracket

end ZassenhausExtension

/-! ### 2. Quantitative Ado's Theorem for principal ideal domains of characteristic zero -/

section AdoPID

private theorem burdeBound_nonneg (r : ℕ) : 0 ≤ burdeBound r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [burdeBound_def, pow_zero, mul_one, Nat.cast_zero, Real.sqrt_zero, div_zero]
  · exact (burdeBound_pos hr).le

/-- **Ado's Quantitative Nil-Representation Theorem for Principal Ideal Domains**: every `R`-Lie
lattice `L` over a principal ideal domain `R` of characteristic zero admits a faithful `R`-Lie
algebra representation `Φ : L →ₗ⁅R⁆ Module.End R V` on a finite free `R`-module `V` of rank at
most `Module.finrank R L + burdeBound (Module.finrank R L)` such that `Φ x` is nilpotent for every
`x ∈ TauCeti.LieAlgebra.nilradical R L`. -/
theorem exists_faithful_nil_rep_of_pid (R : Type u) (L : Type v) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [CharZero R] [LieRing L] [LieAlgebra R L]
    [Module.Free R L] [Module.Finite R L] :
    ∃ (V : Type (max u v)) (_ : AddCommGroup V) (_ : Module R V)
      (_ : Module.Free R V) (_ : Module.Finite R V) (Φ : L →ₗ⁅R⁆ Module.End R V),
      Function.Injective Φ ∧
      (∀ x ∈ TauCeti.LieAlgebra.nilradical R L, IsNilpotent (Φ x)) ∧
      (Module.finrank R V : ℝ) ≤
        (Module.finrank R L : ℝ) + burdeBound (Module.finrank R L) := by
  have : StrongRankCondition R := commRing_strongRankCondition R
  obtain ⟨Lbar, _, _, _, _, ι, hι_inj, hsplit, hnil_pres, _, hrank_nil⟩ :=
    pid_embedding_splittable R L
  obtain ⟨W, _, _, _, _, Ψ, hΨ_inj, hΨ_nilp, hW_bound⟩ := zassenhaus_extension R Lbar hsplit
  let Ψ₀ : L →ₗ⁅R⁆ Module.End R W := Ψ.comp ι
  let Φ : L →ₗ⁅R⁆ Module.End R (L × W) := lieRepProd (LieAlgebra.ad R L) Ψ₀
  have hΦ_inj : Function.Injective Φ := by
    refine lieRepProd_ad_injective Ψ₀ fun x hx_cent hx_ker ↦ ?_
    have hx_nil : x ∈ TauCeti.LieAlgebra.nilradical R L :=
      TauCeti.LieAlgebra.center_le_nilradical R L hx_cent
    have hιx_nil : ι x ∈ TauCeti.LieAlgebra.nilradical R Lbar := hnil_pres x hx_nil
    have hEq : (Ψ.comp (TauCeti.LieAlgebra.nilradical R Lbar).incl) ⟨ι x, hιx_nil⟩ =
        (Ψ.comp (TauCeti.LieAlgebra.nilradical R Lbar).incl) 0 := by
      simpa [Ψ₀] using hx_ker
    have hιx0 : (⟨ι x, hιx_nil⟩ : TauCeti.LieAlgebra.nilradical R Lbar) = 0 := hΨ_inj hEq
    exact hι_inj ((congrArg Subtype.val hιx0).trans (map_zero ι).symm)
  have hΦ_nilp : ∀ x ∈ TauCeti.LieAlgebra.nilradical R L, IsNilpotent (Φ x) := by
    intro x hx
    rw [isNilpotent_lieRepProd_iff]
    exact ⟨TauCeti.LieAlgebra.isNilpotent_ad_of_mem_nilradical hx,
      hΨ_nilp (ι x) (hnil_pres x hx)⟩
  let r := Module.finrank R L
  let s := Module.finrank R (LieAlgebra.radical R L)
  have hW_le_r : (Module.finrank R W : ℝ) ≤ burdeBound r := by
    rw [hrank_nil] at hW_bound
    rcases Nat.eq_zero_or_pos s with hs0 | hspos
    · have hb0 : burdeBound s = 0 := by
        rw [hs0, burdeBound_def, pow_zero, mul_one, Nat.cast_zero, Real.sqrt_zero, div_zero]
      exact (hb0 ▸ hW_bound).trans (burdeBound_nonneg r)
    · have hsr : s ≤ r := Submodule.finrank_le (LieAlgebra.radical R L).toSubmodule
      exact hW_bound.trans (burdeBound_mono hspos hsr)
  refine ⟨L × W, inferInstance, inferInstance, inferInstance, inferInstance, Φ,
    hΦ_inj, hΦ_nilp, ?_⟩
  rw [Module.finrank_prod, Nat.cast_add]
  linarith

/-- **Quantitative Ado Degree Existence**: every `R`-Lie lattice `L` of rank `r` over a principal
ideal domain `R` of characteristic zero admits a faithful representation of some degree
`n ≤ r + burdeBound r`. -/
theorem exists_hasFaithfulRepOfDegree_le_finrank_add_burdeBound (R : Type u) (L : Type v)
    [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [CharZero R]
    [LieRing L] [LieAlgebra R L] [Module.Free R L] [Module.Finite R L] :
    ∃ n : ℕ, HasFaithfulRepOfDegree R L n ∧
      (n : ℝ) ≤ (Module.finrank R L : ℝ) + burdeBound (Module.finrank R L) := by
  have : StrongRankCondition R := commRing_strongRankCondition R
  obtain ⟨V, _, _, _, _, Φ, hΦ_inj, _, hbound⟩ := exists_faithful_nil_rep_of_pid R L
  exact ⟨Module.finrank R V, hasFaithfulRepOfDegree_finrank_of_injective Φ hΦ_inj, hbound⟩

/-- **Ado's Theorem for Principal Ideal Domains**: if `R` is a principal ideal domain of
characteristic zero and `L` is an `R`-Lie lattice of rank `r = Module.finrank R L`, then
`(lieDegree R L : ℝ) ≤ (r : ℝ) + burdeBound r`, where `burdeBound r = burdeEta * 2 ^ r / √r`
and `2.762 < burdeEta < 2.763`. -/
theorem ado_theorem_pid (R : Type u) (L : Type v) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [CharZero R] [LieRing L] [LieAlgebra R L]
    [Module.Free R L] [Module.Finite R L] :
    (lieDegree R L : ℝ) ≤ (Module.finrank R L : ℝ) + burdeBound (Module.finrank R L) := by
  have : StrongRankCondition R := commRing_strongRankCondition R
  obtain ⟨V, _, _, _, _, Φ, hΦ_inj, _, hbound⟩ := exists_faithful_nil_rep_of_pid R L
  exact (Nat.cast_le.mpr (lieDegree_le_finrank_of_injective Φ hΦ_inj)).trans hbound

end AdoPID

/-! ### 3. Non-vacuity check on the Heisenberg integer Lie lattice -/

section ConcreteWitnesses

/-- The 3-dimensional Heisenberg `ℤ`-Lie lattice `TauCeti.heisenberg ℤ` has `ℤ`-rank `3`. -/
theorem heisenberg_int_finrank : Module.finrank ℤ (TauCeti.heisenberg ℤ) = 3 := by
  rw [Module.finrank_eq_card_basis (TauCeti.heisenbergBasis ℤ), Fintype.card_fin]

/-- Specialization of `ado_theorem_pid` to the non-abelian rank-`3` Heisenberg `ℤ`-Lie lattice
`TauCeti.heisenberg ℤ`: `(lieDegree ℤ (TauCeti.heisenberg ℤ) : ℝ) ≤ 3 + burdeBound 3 < 17`. -/
theorem heisenberg_int_ado_bound :
    (lieDegree ℤ (TauCeti.heisenberg ℤ) : ℝ) ≤ 3 + burdeBound 3 ∧
      (lieDegree ℤ (TauCeti.heisenberg ℤ) : ℝ) < 17 := by
  have hmain := ado_theorem_pid ℤ (TauCeti.heisenberg ℤ)
  rw [heisenberg_int_finrank] at hmain
  norm_num at hmain
  refine ⟨hmain, ?_⟩
  have hlt := burdeEta_lt
  have hsq : (1.7 : ℝ) < Real.sqrt 3 := by
    rw [show (1.7 : ℝ) = Real.sqrt (1.7 ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hb3 : burdeBound 3 < 14 := by
    rw [burdeBound_def]
    norm_num
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  linarith

end ConcreteWitnesses

end Papers.arxiv_2310_09867
