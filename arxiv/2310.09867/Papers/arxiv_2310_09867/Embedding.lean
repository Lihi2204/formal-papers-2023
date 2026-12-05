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

public import Mathlib.Algebra.Lie.SemiDirect
public import Papers.arxiv_2310_09867.Neretin
public import Papers.arxiv_2310_09867.Preliminaries

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.Algebra.Lie.Derivation.BaseChange
import TauCeti.Algebra.Lie.SemiDirect.Basic

/-!
# Embedding Lie Lattices into Splittable Lie Lattices

This module formalizes Zozaya's embedding theorem for Lie lattices over principal ideal domains of
characteristic zero under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_09867.pid_embedding_splittable` and
  `Papers.arxiv_2310_09867.pid_embedding_semiDirect`: every Lie lattice over a characteristic-zero
  principal ideal domain embeds into a splittable Lie lattice $\bar{\mathfrak{L}} =
  R_n(\bar{\mathfrak{L}}) \rtimes \bar{\mathfrak{S}}$ preserving the nilpotent radical and
  satisfying $\mathrm{rk}_R R_n(\bar{\mathfrak{L}}) = \mathrm{rk}_R R_s(\mathfrak{L})$.

## Source correspondence

- `main.tex`, Section 1 (`\label{thm: embedding PID}`,
  lines 188--189) and Subsection 3.3 (`\label{thm: embedding}`, lines 430--486): embedding Lie
  lattices over characteristic-zero principal ideal domains into splittable Lie lattices.

## Formalization Notes

None.
-/

public section

open scoped TensorProduct nonZeroDivisors

namespace Papers.arxiv_2310_09867

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

private def lieSubalgebraOfSup {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (P : Submodule R L) (S : LieSubalgebra R L)
    (hPP : ∀ x ∈ P, ∀ y ∈ P, ⁅x, y⁆ ∈ P) (hPS : ∀ x ∈ P, ∀ s ∈ S, ⁅x, s⁆ ∈ P) :
    LieSubalgebra R L :=
  { P ⊔ S.toSubmodule with
    lie_mem' := fun {u₁ u₂} hu₁ hu₂ ↦ by
      obtain ⟨p₁, hp₁, s₁, hs₁, rfl⟩ := Submodule.mem_sup.mp hu₁
      obtain ⟨p₂, hp₂, s₂, hs₂, rfl⟩ := Submodule.mem_sup.mp hu₂; rw [add_lie, lie_add, lie_add]
      refine add_mem (add_mem (Submodule.mem_sup_left (hPP p₁ hp₁ p₂ hp₂))
        (Submodule.mem_sup_left (hPS p₁ hp₁ s₂ hs₂)))
        (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right (S.lie_mem hs₁ hs₂)))
      rw [← lie_skew s₁ p₂]; exact P.neg_mem (hPS p₂ hp₂ s₁ hs₁) }

/-! ### 4. Embedding Lie lattices over principal ideal domains -/

section PIDEmbedding

private theorem exists_nonzero_smul_mem_of_mem_span_fractionRing {R : Type u} {V : Type*}
    [CommRing R] [IsDomain R] [AddCommGroup V] [Module (FractionRing R) V] [Module R V]
    [IsScalarTower R (FractionRing R) V] {N : Submodule R V} {v : V}
    (hv : v ∈ Submodule.span (FractionRing R) (N : Set V)) : ∃ r : R, r ≠ 0 ∧ r • v ∈ N := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact ⟨1, one_ne_zero, by simpa using hx⟩
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨r₁, hr₁, hx₁⟩ := ihx; obtain ⟨r₂, hr₂, hy₂⟩ := ihy
    refine ⟨r₁ * r₂, mul_ne_zero hr₁ hr₂, ?_⟩; rw [smul_add, mul_comm r₁ r₂, mul_smul]
    exact N.add_mem (N.smul_mem r₂ hx₁) (by rw [mul_comm r₂ r₁, mul_smul]; exact N.smul_mem r₁ hy₂)
  | smul c x _ ihx =>
    obtain ⟨r₁, hr₁, hx₁⟩ := ihx; obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) c
    have hb0 : (b : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
    have hbK := (map_ne_zero_iff (algebraMap R (FractionRing R))
      (IsFractionRing.injective R (FractionRing R))).mpr hb0
    refine ⟨(b : R) * r₁, mul_ne_zero hb0 hr₁, ?_⟩
    have hsmul : ((b : R) * r₁) •
        ((algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) b) • x) =
        a • (r₁ • x) := by
      calc ((b : R) * r₁) •
            ((algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) b) • x)
          = (algebraMap R (FractionRing R) ((b : R) * r₁)) •
              ((algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) b) • x) :=
            (IsScalarTower.algebraMap_smul (FractionRing R) _ _).symm
        _ = (algebraMap R (FractionRing R) a * algebraMap R (FractionRing R) r₁) • x := by
            rw [map_mul, smul_smul]; congr 1; rw [mul_right_comm, mul_div_cancel₀ _ hbK, mul_comm]
        _ = a • (r₁ • x) := by
            rw [mul_smul, IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul]
    rw [hsmul]; exact N.smul_mem a hx₁

private theorem exists_nonzero_smul_mapsTo_of_fg_le_span_fractionRing {R : Type u} {V : Type*}
    [CommRing R] [IsDomain R] [AddCommGroup V] [Module (FractionRing R) V] [Module R V]
    [IsScalarTower R (FractionRing R) V] {P N : Submodule R V}
    (hP : P.FG) (hPN : (P : Set V) ⊆ Submodule.span (FractionRing R) (N : Set V)) :
    ∃ r : R, r ≠ 0 ∧ ∀ p ∈ P, r • p ∈ N := by
  classical
  obtain ⟨s, hs⟩ := hP
  suffices ∀ t : Finset V, (t : Set V) ⊆ Submodule.span (FractionRing R) (N : Set V) →
      ∃ r : R, r ≠ 0 ∧ ∀ p ∈ Submodule.span R (t : Set V), r • p ∈ N by
    obtain ⟨r, hr, hrmem⟩ := this s (Submodule.subset_span.trans (hs ▸ hPN))
    exact ⟨r, hr, fun p hp ↦ hrmem p (hs ▸ hp)⟩
  intro t; induction t using Finset.induction_on with
  | empty =>
    intro _; refine ⟨1, one_ne_zero, fun p hp ↦ ?_⟩
    rw [Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot] at hp; simp [hp]
  | insert v t _ iht =>
    intro hsub
    obtain ⟨r₁, hr₁, hv₁⟩ := exists_nonzero_smul_mem_of_mem_span_fractionRing
      (hsub (Finset.mem_coe.mpr (Finset.mem_insert_self v t)))
    obtain ⟨r₂, hr₂, ht₂⟩ := iht
      (fun x hx ↦ hsub (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hx))))
    refine ⟨r₁ * r₂, mul_ne_zero hr₁ hr₂, fun p hp ↦ ?_⟩
    rw [Finset.coe_insert, Submodule.mem_span_insert] at hp; obtain ⟨a, q, hq, rfl⟩ := hp
    rw [smul_add, mul_comm r₁ r₂, mul_smul]
    refine N.add_mem (by rw [smul_comm r₁ a v, ← mul_smul]; exact N.smul_mem (r₂ * a) hv₁) ?_
    rw [mul_comm r₂ r₁, mul_smul]; exact N.smul_mem r₁ (ht₂ q hq)

/-- Every Lie lattice `L` over a principal ideal domain `R` of characteristic zero embeds into a
splittable `R`-Lie lattice `L'` whose nilpotent radical contains the image of `nilradical R L` and
has `R`-rank equal to `finrank R (radical R L)`. -/
theorem pid_embedding_splittable (R : Type u) (L : Type v)
    [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [CharZero R]
    [LieRing L] [LieAlgebra R L] [Module.Free R L] [Module.Finite R L] :
    ∃ (L' : Type (max u v)) (_ : LieRing L') (_ : LieAlgebra R L')
      (_ : Module.Free R L') (_ : Module.Finite R L') (ι : L →ₗ⁅R⁆ L'),
      Function.Injective ι ∧ IsSplittable R L' ∧
      (∀ x ∈ TauCeti.LieAlgebra.nilradical R L, ι x ∈ TauCeti.LieAlgebra.nilradical R L') ∧
      (TauCeti.LieAlgebra.nilradical R L).toSubmodule.map ι.toLinearMap ≤
        (TauCeti.LieAlgebra.nilradical R L').toSubmodule ∧
      Module.finrank R (TauCeti.LieAlgebra.nilradical R L') =
        Module.finrank R (LieAlgebra.radical R L) := by
  let K := FractionRing R
  have hcharK : CharZero K := ⟨fun a b hab ↦ Nat.cast_injective (R := R) <|
    IsFractionRing.injective R K <| by simpa only [map_natCast] using hab⟩
  let L_K := K ⊗[R] L
  obtain ⟨L'_K, _, _, _, f, S'_K, r, x', M, hf_inj, hCompl_K, _, hrank_K, hrange_K,
    hM_0, hM_last, hM_step⟩ := neretin_embedding_structured K L_K
  let _ : Module R L'_K := Module.compHom L'_K (algebraMap R K)
  have hST : IsScalarTower R K L'_K := ⟨fun a c w ↦ by
    rw [Algebra.smul_def]; exact mul_smul (algebraMap R K a) c w⟩
  let _ : LieAlgebra R L'_K := ⟨fun a w₁ w₂ ↦ by
    change ⁅w₁, (algebraMap R K a) • w₂⁆ = (algebraMap R K a) • ⁅w₁, w₂⁆
    exact lie_smul (algebraMap R K a) w₁ w₂⟩
  let g : L →ₗ⁅R⁆ L'_K :=
    { toFun := fun u ↦ f (scalarExtLieHom R L u), map_add' := fun _ _ ↦ by rw [map_add, map_add]
      map_smul' := fun a u ↦ by
        change f (scalarExtLieHom R L (a • u)) = (algebraMap R K a) • f (scalarExtLieHom R L u)
        rw [map_smul (scalarExtLieHom R L), ← IsScalarTower.algebraMap_smul K a, map_smul]
      map_lie' := fun {_ _} ↦ by rw [(scalarExtLieHom R L).map_lie, f.map_lie] }
  have hg_inj : Function.Injective g := hf_inj.comp (scalarExtLieHom_injective R L)
  have hexists_NLat : ∀ (k : ℕ) (hk : k ≤ r), ∃ N_k : Submodule R L'_K,
      N_k.FG ∧ Submodule.span K (N_k : Set L'_K) = M ⟨k, Nat.lt_succ_of_le hk⟩ ∧
      (TauCeti.LieAlgebra.nilradical R L).toSubmodule.map g.toLinearMap ≤ N_k ∧
      (∀ n ∈ N_k, ∀ u : L, ⁅n, g u⁆ ∈ N_k) ∧ (∀ n₁ ∈ N_k, ∀ n₂ ∈ N_k, ⁅n₁, n₂⁆ ∈ N_k) := by
    intro k; induction k with
    | zero =>
      intro _
      let N₀ := (TauCeti.LieAlgebra.nilradical R L).toSubmodule.map g.toLinearMap
      have hN₀_span : Submodule.span K (N₀ : Set L'_K) = M 0 := by
        rw [hM_0, ← baseChange_nilradical_fractionRing R L, LieSubmodule.coe_baseChange,
          Submodule.baseChange_eq_span, Submodule.map_span]
        congr 1; ext z; refine ⟨?_, ?_⟩
        · rintro ⟨x, hx, rfl⟩; refine ⟨(1 : K) ⊗ₜ[R] x, ⟨x, hx, rfl⟩, ?_⟩
          change f ((1 : K) ⊗ₜ[R] x) = f (scalarExtLieHom R L x); rw [scalarExtLieHom_apply]
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; refine ⟨x, hx, ?_⟩
          change f (scalarExtLieHom R L x) = f ((1 : K) ⊗ₜ[R] x); rw [scalarExtLieHom_apply]
      refine ⟨N₀, (IsNoetherian.noetherian _).map g.toLinearMap, hN₀_span, le_rfl, ?_, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩ u; change ⁅g x, g u⁆ ∈ N₀; rw [← g.map_lie]
        refine ⟨⁅x, u⁆, ?_, rfl⟩; rw [← lie_skew x u]
        exact (TauCeti.LieAlgebra.nilradical R L).neg_mem
          ((TauCeti.LieAlgebra.nilradical R L).lie_mem hx)
      · rintro _ ⟨x₁, _, rfl⟩ _ ⟨x₂, hx₂, rfl⟩; change ⁅g x₁, g x₂⁆ ∈ N₀; rw [← g.map_lie]
        exact ⟨⁅x₁, x₂⁆, (TauCeti.LieAlgebra.nilradical R L).lie_mem hx₂, rfl⟩
    | succ k ih =>
      intro hk1
      obtain ⟨N_k, hNk_fg, hNk_span, hNk_ge, hNk_L, hNk_self⟩ := ih (Nat.le_of_succ_le hk1)
      let m : Fin r := ⟨k, hk1⟩
      have hNk_span' : Submodule.span K (N_k : Set L'_K) = M m.castSucc := hNk_span
      obtain ⟨hM_succ, _, hlie_m_L, hlie_m_M⟩ := hM_step m
      let α_lin : L →ₗ[R] L'_K :=
        { toFun := fun u ↦ ⁅x' m, g u⁆, map_add' := fun _ _ ↦ by rw [map_add, lie_add],
          map_smul' := fun a _ ↦ by rw [map_smul, lie_smul, RingHom.id_apply] }
      have hα_fg : (LinearMap.range α_lin).FG := by
        rw [LinearMap.range_eq_map]; exact (Module.Finite.fg_top (R := R) (M := L)).map α_lin
      obtain ⟨μ₁, hμ₁, hμ₁_mem⟩ := exists_nonzero_smul_mapsTo_of_fg_le_span_fractionRing hα_fg
        (by rintro _ ⟨u, rfl⟩; rw [hNk_span']; exact hlie_m_L (scalarExtLieHom R L u))
      let β_lin : N_k →ₗ[R] L'_K :=
        { toFun := fun w ↦ ⁅x' m, (w : L'_K)⁆, map_add' := fun w₁ w₂ ↦ lie_add (x' m) w₁.1 w₂.1,
          map_smul' := fun a w ↦ lie_smul a (x' m) w.1 }
      have hβ_fg : (LinearMap.range β_lin).FG := by
        have : Module.Finite R N_k := Module.Finite.iff_fg.mpr hNk_fg
        rw [LinearMap.range_eq_map]; exact (Module.Finite.fg_top (R := R) (M := N_k)).map β_lin
      obtain ⟨μ₂, hμ₂, hμ₂_mem⟩ := exists_nonzero_smul_mapsTo_of_fg_le_span_fractionRing hβ_fg
        (by rintro _ ⟨w, rfl⟩; rw [hNk_span']
            exact hlie_m_M w.1 (hNk_span' ▸ Submodule.subset_span w.2))
      let μ : R := μ₁ * μ₂; let x'' : L'_K := μ • x' m
      have hx''_L : ∀ u : L, ⁅x'', g u⁆ ∈ N_k := fun u ↦ by
        change ⁅(μ₁ * μ₂) • x' m, g u⁆ ∈ N_k; rw [smul_lie, mul_comm μ₁ μ₂, mul_smul]
        exact N_k.smul_mem μ₂ (hμ₁_mem _ ⟨u, rfl⟩)
      have hx''_Nk : ∀ w ∈ N_k, ⁅x'', w⁆ ∈ N_k := fun w hw ↦ by
        change ⁅(μ₁ * μ₂) • x' m, w⁆ ∈ N_k; rw [smul_lie, mul_smul]
        exact N_k.smul_mem μ₁ (hμ₂_mem _ ⟨⟨w, hw⟩, rfl⟩)
      let N_succ : Submodule R L'_K := N_k ⊔ (R ∙ x'')
      have hNsucc_span : Submodule.span K (N_succ : Set L'_K) = M m.succ := by
        rw [hM_succ, ← hNk_span']; apply le_antisymm
        · rw [Submodule.span_le]; intro z hz
          obtain ⟨w, hw, y₀, hy₀, rfl⟩ := Submodule.mem_sup.mp hz
          obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy₀
          refine add_mem (Submodule.mem_sup_left (Submodule.subset_span hw))
            (Submodule.mem_sup_right ?_)
          change a • (μ • x' m) ∈ K ∙ x' m; rw [← mul_smul, ← IsScalarTower.algebraMap_smul K]
          exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self (x' m))
        · refine sup_le (Submodule.span_mono (le_sup_left : N_k ≤ N_succ))
            ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
          have hμK := (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr
            (mul_ne_zero hμ₁ hμ₂)
          have hx'_eq : x' m = (algebraMap R K μ)⁻¹ • x'' := by
            change x' m = (algebraMap R K μ)⁻¹ • (μ • x' m)
            rw [← IsScalarTower.algebraMap_smul K μ, inv_smul_smul₀ hμK]
          rw [hx'_eq]; exact Submodule.smul_mem _ _
            (Submodule.subset_span (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
      refine ⟨N_succ, hNk_fg.sup (Submodule.fg_span_singleton x''), hNsucc_span,
        hNk_ge.trans le_sup_left, ?_, ?_⟩
      · intro n hn u; obtain ⟨w, hw, y₀, hy₀, rfl⟩ := Submodule.mem_sup.mp hn
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy₀; rw [add_lie, smul_lie]
        exact Submodule.mem_sup_left (N_k.add_mem (hNk_L w hw u) (N_k.smul_mem a (hx''_L u)))
      · intro n₁ hn₁ n₂ hn₂
        obtain ⟨w₁, hw₁, y₁, hy₁, rfl⟩ := Submodule.mem_sup.mp hn₁
        obtain ⟨a₁, rfl⟩ := Submodule.mem_span_singleton.mp hy₁
        obtain ⟨w₂, hw₂, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hn₂
        obtain ⟨a₂, rfl⟩ := Submodule.mem_span_singleton.mp hy₂
        have hbr : ⁅w₁ + a₁ • x'', w₂ + a₂ • x''⁆ =
            ⁅w₁, w₂⁆ - a₂ • ⁅x'', w₁⁆ + a₁ • ⁅x'', w₂⁆ := by
          simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, add_zero]
          rw [← lie_skew w₁ x'', smul_neg]; abel
        rw [hbr]; exact Submodule.mem_sup_left (N_k.add_mem
          (N_k.sub_mem (hNk_self w₁ hw₁ w₂ hw₂) (N_k.smul_mem a₂ (hx''_Nk w₁ hw₁)))
          (N_k.smul_mem a₁ (hx''_Nk w₂ hw₂)))
  obtain ⟨N_r, hNr_fg, hNr_span, hNr_ge, hNr_L, hNr_self⟩ := hexists_NLat r le_rfl
  rw [show (⟨r, Nat.lt_succ_of_le le_rfl⟩ : Fin (r + 1)) = Fin.last r from rfl,
    hM_last] at hNr_span
  let NLat : LieSubalgebra R L'_K :=
    { N_r with
      lie_mem' := fun {x y} hx hy ↦ hNr_self x hx y hy }
  have hNLat_le_nilK : (NLat : Set L'_K) ⊆ TauCeti.LieAlgebra.nilradical K L'_K := fun x hx ↦ by
    have hx_sp : x ∈ Submodule.span K (N_r : Set L'_K) := Submodule.subset_span hx
    rwa [hNr_span] at hx_sp
  have hNLat_nil : LieRing.IsNilpotent NLat := by
    let inclNil : NLat →ₗ⁅ℤ⁆ ↥(TauCeti.LieAlgebra.nilradical K L'_K) :=
      { toFun := fun x ↦ ⟨x.1, hNLat_le_nilK x.2⟩,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, map_lie' := fun {_ _} ↦ rfl }
    exact Function.Injective.lieAlgebra_isNilpotent (f := inclNil) fun _ _ hxy ↦ Subtype.ext
      (congrArg (fun z : ↥(TauCeti.LieAlgebra.nilradical K L'_K) ↦ (z : L'_K)) hxy)
  let NLatPow : ℕ → Submodule R L'_K := fun k ↦ Nat.rec NLat.toSubmodule
    (fun _ prev ↦ Submodule.span R { z : L'_K | ∃ x ∈ prev, ∃ y ∈ NLat, ⁅x, y⁆ = z }) k
  have hNLatPow_le : ∀ k : ℕ, NLatPow k ≤ NLat.toSubmodule := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ _ ih =>
      refine Submodule.span_le.mpr ?_; rintro _ ⟨x, hx, y, hy, rfl⟩; exact NLat.lie_mem (ih hx) hy
  have hNLatPow_L : ∀ (k : ℕ), ∀ x ∈ NLatPow k, ∀ u : L, ⁅x, g u⁆ ∈ NLatPow k := fun k ↦ by
    induction k with
    | zero => exact hNr_L
    | succ _ ih =>
      intro x hx u; induction hx using Submodule.span_induction with
      | mem _ hz =>
        obtain ⟨a, ha, b, hb, rfl⟩ := hz
        have hjac : ⁅⁅a, b⁆, g u⁆ = ⁅⁅a, g u⁆, b⁆ + ⁅a, ⁅b, g u⁆⁆ := by
          rw [← lie_skew ⁅a, b⁆ (g u), leibniz_lie, neg_add, ← lie_skew (g u) a,
            ← lie_skew (g u) b]; simp only [neg_lie, lie_neg, neg_neg]
        rw [hjac]; exact add_mem (Submodule.subset_span ⟨⁅a, g u⁆, ih a ha u, b, hb, rfl⟩)
          (Submodule.subset_span ⟨a, ha, ⁅b, g u⁆, hNr_L b hb u, rfl⟩)
      | zero => simp
      | add _ _ _ _ ih₁ ih₂ => rw [add_lie]; exact add_mem ih₁ ih₂
      | smul a _ _ ih₁ => rw [smul_lie]; exact Submodule.smul_mem _ a ih₁
  have hNLatPow_lie : ∀ (i j : ℕ), ∀ x ∈ NLatPow i, ∀ y ∈ NLatPow j,
      ⁅x, y⁆ ∈ NLatPow (i + j + 1) := by
    intro i j; induction j generalizing i with
    | zero => intro x hx y hy; rw [Nat.add_zero]; exact Submodule.subset_span ⟨x, hx, y, hy, rfl⟩
    | succ j ih =>
      intro x hx y hy; induction hy using Submodule.span_induction with
      | mem _ hz =>
        obtain ⟨a, ha, b, hb, rfl⟩ := hz
        rw [leibniz_lie, show i + (j + 1) + 1 = (i + j + 1) + 1 by omega]
        refine add_mem (Submodule.subset_span ⟨⁅x, a⁆, ih i x hx a ha, b, hb, rfl⟩) ?_
        rw [← lie_skew a ⁅x, b⁆]; refine neg_mem ?_
        have hxb : ⁅x, b⁆ ∈ NLatPow (i + 1) := Submodule.subset_span ⟨x, hx, b, hb, rfl⟩
        exact (by omega : (i + 1) + j + 1 = (i + j + 1) + 1) ▸ ih (i + 1) ⁅x, b⁆ hxb a ha
      | zero => simp
      | add _ _ _ _ ih₁ ih₂ => rw [lie_add]; exact add_mem ih₁ ih₂
      | smul a _ _ ih₁ => rw [lie_smul]; exact Submodule.smul_mem _ a ih₁
  obtain ⟨c₀, hc₀⟩ := (LieModule.isNilpotent_iff R NLat NLat).mp hNLat_nil
  have hNLatPow_le_lcs : ∀ k : ℕ, NLatPow k ≤
      (LieModule.lowerCentralSeries R NLat NLat k).toSubmodule.map NLat.toSubmodule.subtype := by
    intro k; induction k with
    | zero => rw [LieModule.lowerCentralSeries_zero]; exact fun x hx ↦ ⟨⟨x, hx⟩, trivial, rfl⟩
    | succ _ ih =>
      rw [LieModule.lowerCentralSeries_succ]; refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, hx, y, hy, rfl⟩; obtain ⟨x₀, hx₀, rfl⟩ := ih hx
      exact ⟨-⁅(⟨y, hy⟩ : NLat), x₀⁆,
        neg_mem (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) hx₀), lie_skew (x₀ : L'_K) y⟩
  have hlcs_add : ∀ d : ℕ, LieModule.lowerCentralSeries R NLat NLat (c₀ + d) = ⊥ := fun d ↦ by
    induction d with
    | zero => simpa using hc₀
    | succ d ih => rw [Nat.add_succ, LieModule.lowerCentralSeries_succ, ih, LieSubmodule.lie_bot]
  let c : ℕ := c₀ + 1
  have hc_vanish : ∀ k : ℕ, c ≤ k → NLatPow k = ⊥ := fun k hk ↦ by
    rw [eq_bot_iff]; refine (hNLatPow_le_lcs k).trans ?_; rintro _ ⟨x, hx, rfl⟩
    have hlcs_k : LieModule.lowerCentralSeries R NLat NLat k = ⊥ :=
      (show k = c₀ + (k - c₀) by omega) ▸ hlcs_add (k - c₀)
    have hx0 : x = 0 := (LieSubmodule.mem_bot x).mp (hlcs_k ▸ hx); simp [hx0]
  let π_S'_K : L'_K →ₗ⁅K⁆ ↥S'_K :=
    ((TauCeti.LieAlgebra.nilradical K L'_K).quotientEquivOfIsCompl S'_K hCompl_K).toLieHom.comp
      (TauCeti.LieAlgebra.nilradical K L'_K).mkQ
  let p_S_R : L'_K →ₗ⁅R⁆ L'_K :=
    { toFun := fun w ↦ (π_S'_K w : L'_K)
      map_add' := fun w₁ w₂ ↦ congrArg Subtype.val (map_add π_S'_K w₁ w₂)
      map_smul' := fun a w ↦ congrArg Subtype.val (map_smul π_S'_K (algebraMap R K a) w)
      map_lie' := fun {w₁ w₂} ↦ congrArg Subtype.val (π_S'_K.map_lie w₁ w₂) }
  let p_N_R : L'_K →ₗ[R] L'_K := LinearMap.id - p_S_R.toLinearMap
  have hp_N_mem : ∀ w : L'_K, p_N_R w ∈ TauCeti.LieAlgebra.nilradical K L'_K := fun w ↦ by
    rw [← LieIdeal.mkQ_ker (TauCeti.LieAlgebra.nilradical K L'_K), LieHom.mem_ker]
    change (TauCeti.LieAlgebra.nilradical K L'_K).mkQ (w - (π_S'_K w : L'_K)) = 0
    rw [map_sub, sub_eq_zero]
    have hsymm := ((TauCeti.LieAlgebra.nilradical K L'_K).quotientEquivOfIsCompl S'_K
      hCompl_K).symm_apply_apply ((TauCeti.LieAlgebra.nilradical K L'_K).mkQ w)
    rw [LieIdeal.quotientEquivOfIsCompl_symm_apply] at hsymm; exact hsymm.symm
  let S_bar : LieSubalgebra R L'_K := (p_S_R.comp g).range
  have hS_bar_le : (S_bar : Set L'_K) ⊆ S'_K := by rintro _ ⟨u, rfl⟩; exact (π_S'_K (g u)).2
  have hpN_fg : (LinearMap.range (p_N_R.comp g.toLinearMap)).FG := by
    rw [LinearMap.range_eq_map]; exact (Module.Finite.fg_top (R := R) (M := L)).map _
  obtain ⟨lam, hlam, hlam_mem⟩ := exists_nonzero_smul_mapsTo_of_fg_le_span_fractionRing hpN_fg
    (by rintro _ ⟨u, rfl⟩; change p_N_R (g u) ∈ Submodule.span K (N_r : Set L'_K)
        rw [hNr_span]; exact hp_N_mem (g u))
  have hlamK := (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hlam
  let μ_inv : K := (algebraMap R K lam)⁻¹
  let scaleMap : K → (L'_K →ₗ[R] L'_K) := fun q ↦
    { toFun := fun w ↦ q • w, map_add' := fun w₁ w₂ ↦ smul_add q w₁ w₂
      map_smul' := fun a w ↦ by
        change q • ((algebraMap R K a) • w) = (algebraMap R K a) • (q • w)
        rw [smul_smul, mul_comm, ← smul_smul] }
  let termSub : ℕ → Submodule R L'_K := fun i ↦ (NLatPow i).map (scaleMap (μ_inv ^ (i + 1)))
  let NBarPre : ℕ → Submodule R L'_K := fun n ↦ Nat.rec ⊥ (fun i prev ↦ prev ⊔ termSub i) n
  let N_bar_sub : Submodule R L'_K := NBarPre c
  have hterm_le_pre : ∀ {i n : ℕ}, i < n → termSub i ≤ NBarPre n := by
    intro i n; induction n with
    | zero => intro h; exact absurd h (Nat.not_lt_zero i)
    | succ n ih =>
      intro h; rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
      · exact (ih hlt).trans le_sup_left
      · exact le_sup_right
  have hN_bar_fg : N_bar_sub.FG := by
    have hpow_fg : ∀ i : ℕ, (NLatPow i).FG := fun i ↦ by
      have : Module.Finite R NLat := Module.Finite.iff_fg.mpr hNr_fg
      have heq_map : ((NLatPow i).comap NLat.toSubmodule.subtype).map NLat.toSubmodule.subtype =
          NLatPow i := by
        rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr (hNLatPow_le i)]
      exact heq_map ▸ (IsNoetherian.noetherian _).map NLat.toSubmodule.subtype
    suffices ∀ n : ℕ, (NBarPre n).FG from this c
    intro n; induction n with
    | zero => exact Submodule.fg_bot
    | succ n ih => exact ih.sup ((hpow_fg n).map _)
  have hNLat_le_N_bar : NLat.toSubmodule ≤ N_bar_sub := fun n hn ↦
    hterm_le_pre (Nat.succ_pos c₀) ⟨lam • n, NLat.smul_mem lam hn, by
      change (μ_inv ^ 1) • ((algebraMap R K lam) • n) = n
      rw [pow_one, smul_smul, inv_mul_cancel₀ hlamK, one_smul]⟩
  have hpN_in_N_bar : ∀ u : L, p_N_R (g u) ∈ N_bar_sub := fun u ↦
    hterm_le_pre (Nat.succ_pos c₀) ⟨lam • p_N_R (g u), hlam_mem _ ⟨u, rfl⟩, by
      change (μ_inv ^ 1) • ((algebraMap R K lam) • p_N_R (g u)) = p_N_R (g u)
      rw [pow_one, smul_smul, inv_mul_cancel₀ hlamK, one_smul]⟩
  have hN_bar_le_nilK : (N_bar_sub : Set L'_K) ⊆ TauCeti.LieAlgebra.nilradical K L'_K := by
    suffices ∀ n : ℕ, NBarPre n ≤
        (TauCeti.LieAlgebra.nilradical K L'_K).toSubmodule.restrictScalars R from this c
    intro n; induction n with
    | zero => exact bot_le
    | succ n ih =>
      refine sup_le ih ?_; rintro _ ⟨w, hw, rfl⟩
      exact (TauCeti.LieAlgebra.nilradical K L'_K).smul_mem (μ_inv ^ (n + 1))
        (hNLat_le_nilK (hNLatPow_le n hw))
  have hterm_lie_term : ∀ (i j : ℕ), ∀ x ∈ termSub i, ∀ y ∈ termSub j, ⁅x, y⁆ ∈ N_bar_sub := by
    rintro i j _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    change ⁅(μ_inv ^ (i + 1)) • a, (μ_inv ^ (j + 1)) • b⁆ ∈ N_bar_sub
    rw [smul_lie, lie_smul, smul_smul, ← pow_add, show i + 1 + (j + 1) = (i + j + 1) + 1 by omega]
    have hab := hNLatPow_lie i j a ha b hb
    rcases lt_or_ge (i + j + 1) c with hlt | hge
    · exact hterm_le_pre hlt ⟨⁅a, b⁆, hab, rfl⟩
    · rw [hc_vanish (i + j + 1) hge, Submodule.mem_bot] at hab
      rw [hab, smul_zero]; exact N_bar_sub.zero_mem
  have hN_bar_lie : ∀ x ∈ N_bar_sub, ∀ y ∈ N_bar_sub, ⁅x, y⁆ ∈ N_bar_sub := by
    suffices ∀ (n m : ℕ), ∀ x ∈ NBarPre n, ∀ y ∈ NBarPre m, ⁅x, y⁆ ∈ N_bar_sub from this c c
    intro n; induction n with
    | zero => intro _ x hx _ _; rw [(Submodule.mem_bot R).mp hx, zero_lie]; exact N_bar_sub.zero_mem
    | succ n ihn =>
      intro m; induction m with
      | zero =>
        intro _ _ y hy; rw [(Submodule.mem_bot R).mp hy, lie_zero]; exact N_bar_sub.zero_mem
      | succ m ihm =>
        intro x hx y hy; obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx
        obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hy; rw [add_lie, lie_add, lie_add]
        exact add_mem (add_mem (ihn m x₁ hx₁ y₁ hy₁)
          (ihn (m + 1) x₁ hx₁ y₂ (Submodule.mem_sup_right hy₂)))
          (add_mem (ihm x₂ (Submodule.mem_sup_right hx₂) y₁ hy₁)
            (hterm_lie_term n m x₂ hx₂ y₂ hy₂))
  have hN_bar_S_bar : ∀ x ∈ N_bar_sub, ∀ σ ∈ S_bar, ⁅x, σ⁆ ∈ N_bar_sub := by
    have hterm_S : ∀ (i : ℕ), i < c → ∀ x ∈ termSub i, ∀ σ ∈ S_bar, ⁅x, σ⁆ ∈ N_bar_sub := by
      rintro i hi _ ⟨a, ha, rfl⟩ _ ⟨u, rfl⟩
      let b : L'_K := lam • p_N_R (g u); have hb : b ∈ NLat := hlam_mem _ ⟨u, rfl⟩
      have hgu_eq : (p_S_R.comp g).toLinearMap u = g u - μ_inv • b := by
        have hpN_eq : p_N_R (g u) = μ_inv • b := by
          change p_N_R (g u) = μ_inv • ((algebraMap R K lam) • p_N_R (g u))
          rw [smul_smul, inv_mul_cancel₀ hlamK, one_smul]
        change p_S_R (g u) = g u - μ_inv • b
        rw [← hpN_eq]; change p_S_R (g u) = g u - (g u - p_S_R (g u)); abel
      change ⁅(μ_inv ^ (i + 1)) • a, (p_S_R.comp g).toLinearMap u⁆ ∈ N_bar_sub
      rw [hgu_eq, lie_sub, smul_lie, smul_lie, lie_smul, smul_smul, ← pow_succ]
      refine N_bar_sub.sub_mem (hterm_le_pre hi ⟨⁅a, g u⁆, hNLatPow_L i a ha u, rfl⟩) ?_
      have hab := hNLatPow_lie i 0 a ha b hb
      rcases lt_or_ge (i + 1) c with hlt | hge
      · exact hterm_le_pre hlt ⟨⁅a, b⁆, hab, rfl⟩
      · rw [hc_vanish (i + 1) hge, Submodule.mem_bot] at hab
        rw [hab, smul_zero]; exact N_bar_sub.zero_mem
    suffices ∀ (n : ℕ), n ≤ c → ∀ x ∈ NBarPre n, ∀ σ ∈ S_bar, ⁅x, σ⁆ ∈ N_bar_sub from this c le_rfl
    intro n; induction n with
    | zero => intro _ x hx _ _; rw [(Submodule.mem_bot R).mp hx, zero_lie]; exact N_bar_sub.zero_mem
    | succ n ih =>
      intro hn x hx σ hσ; obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx; rw [add_lie]
      exact add_mem (ih (Nat.le_of_succ_le hn) x₁ hx₁ σ hσ) (hterm_S n hn x₂ hx₂ σ hσ)
  let L_bar : LieSubalgebra R L'_K := lieSubalgebraOfSup N_bar_sub S_bar hN_bar_lie hN_bar_S_bar
  have hS_bar_fg : S_bar.toSubmodule.FG := by
    change (LinearMap.range (p_S_R.comp g).toLinearMap).FG
    rw [LinearMap.range_eq_map]; exact (Module.Finite.fg_top (R := R) (M := L)).map _
  have hL_bar_fin : Module.Finite R L_bar := Module.Finite.iff_fg.mpr (hN_bar_fg.sup hS_bar_fg)
  have hL_bar_tf : Module.IsTorsionFree R L_bar :=
    Module.IsTorsionFree.of_smul_eq_zero fun a w haw ↦ by
      have h0 : a • (w : L'_K) = 0 := congrArg Subtype.val haw
      rw [← IsScalarTower.algebraMap_smul K a (w : L'_K), smul_eq_zero] at h0
      exact (h0.imp_left fun ha0 ↦
        IsFractionRing.injective R K (ha0.trans (map_zero _).symm)).imp_right Subtype.ext
  have hL_bar_free : Module.Free R L_bar := Module.free_of_finite_type_torsion_free'
  have hg_mem_L_bar : ∀ u : L, g u ∈ L_bar := fun u ↦ by
    have hsplit : g u = p_N_R (g u) + (p_S_R.comp g) u := by
      change g u = (g u - p_S_R (g u)) + p_S_R (g u); abel
    rw [hsplit]; exact Submodule.add_mem_sup (hpN_in_N_bar u) ⟨u, rfl⟩
  let ι : L →ₗ⁅R⁆ L_bar :=
    { toFun := fun u ↦ ⟨g u, hg_mem_L_bar u⟩, map_add' := fun u₁ u₂ ↦ Subtype.ext (map_add g u₁ u₂)
      map_smul' := fun a u ↦ Subtype.ext (map_smul g a u)
      map_lie' := fun {u₁ u₂} ↦ Subtype.ext (g.map_lie u₁ u₂) }
  have hι_inj : Function.Injective ι := fun _ _ hu ↦ hg_inj (congrArg Subtype.val hu)
  let N_bar_I : LieIdeal R L_bar :=
    { carrier := { w : L_bar | (w : L'_K) ∈ N_bar_sub }
      add_mem' := fun {_ _} hw₁ hw₂ ↦ N_bar_sub.add_mem hw₁ hw₂
      zero_mem' := N_bar_sub.zero_mem, smul_mem' := fun a {_} hw ↦ N_bar_sub.smul_mem a hw
      lie_mem := fun {v w} hw ↦ by
        obtain ⟨n, hn, s, hs, hns⟩ := Submodule.mem_sup.mp v.2
        change ⁅(v : L'_K), (w : L'_K)⁆ ∈ N_bar_sub; rw [← hns, add_lie]
        refine N_bar_sub.add_mem (hN_bar_lie n hn w.1 hw) ?_
        rw [← lie_skew s w.1]; exact N_bar_sub.neg_mem (hN_bar_S_bar w.1 hw s hs) }
  let S_bar_sub : LieSubalgebra R L_bar :=
    { carrier := { w : L_bar | (w : L'_K) ∈ S_bar }
      add_mem' := fun {_ _} hw₁ hw₂ ↦ S_bar.add_mem hw₁ hw₂, zero_mem' := S_bar.zero_mem
      smul_mem' := fun a {_} hw ↦ S_bar.smul_mem a hw
      lie_mem' := fun {_ _} hw₁ hw₂ ↦ S_bar.lie_mem hw₁ hw₂ }
  have hCompl_bar : IsCompl N_bar_I.toSubmodule S_bar_sub.toSubmodule := by
    refine ⟨Submodule.disjoint_def.mpr fun w hwN hwS ↦ Subtype.ext
        (Submodule.disjoint_def.mp hCompl_K.disjoint (w : L'_K)
          (hN_bar_le_nilK hwN) (hS_bar_le hwS)), codisjoint_iff.mpr ?_⟩
    rw [eq_top_iff]; intro w _; obtain ⟨n, hn, s, hs, hns⟩ := Submodule.mem_sup.mp w.2
    exact (Subtype.ext hns : (⟨n, Submodule.mem_sup_left hn⟩ : L_bar) +
      ⟨s, Submodule.mem_sup_right hs⟩ = w) ▸ Submodule.add_mem_sup hn hs
  have hspan_L_bar : Submodule.span K (L_bar : Set L'_K) = ⊤ := by
    rw [eq_top_iff, ← hrange_K]; refine sup_le ?_ ?_
    · rintro _ ⟨z, rfl⟩; induction z using TensorProduct.inductionOn with
      | tmul c u =>
        change f (c ⊗ₜ[R] u) ∈ Submodule.span K (L_bar : Set L'_K)
        have hc : c ⊗ₜ[R] u = c • scalarExtLieHom R L u := by
          rw [scalarExtLieHom_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hc, map_smul]; exact Submodule.smul_mem _ c (Submodule.subset_span (hg_mem_L_bar u))
      | add _ _ ih₁ ih₂ => rw [map_add]; exact add_mem ih₁ ih₂
    · rw [← hNr_span]
      exact Submodule.span_mono fun x hx ↦ Submodule.mem_sup_left (hNLat_le_N_bar hx)
  let e_K_lin : K ⊗[R] L_bar →ₗ[K] L'_K := TensorProduct.AlgebraTensorModule.lift
    { toFun := fun c ↦ c • L_bar.toSubmodule.subtype
      map_add' := fun c₁ c₂ ↦ LinearMap.ext fun w ↦ add_smul c₁ c₂ (w : L'_K)
      map_smul' := fun c₁ c₂ ↦ LinearMap.ext fun w ↦ mul_smul c₁ c₂ (w : L'_K) }
  let e_K_hom : K ⊗[R] L_bar →ₗ⁅K⁆ L'_K :=
    { e_K_lin with
      map_lie' := fun {z₁ z₂} ↦ by
        change e_K_lin ⁅z₁, z₂⁆ = ⁅e_K_lin z₁, e_K_lin z₂⁆
        induction z₁ using TensorProduct.inductionOn with
        | tmul c₁ w₁ =>
          induction z₂ using TensorProduct.inductionOn with
          | tmul c₂ w₂ =>
            change (c₁ * c₂) • ⁅(w₁ : L'_K), (w₂ : L'_K)⁆ = ⁅c₁ • (w₁ : L'_K), c₂ • (w₂ : L'_K)⁆
            rw [smul_lie, lie_smul, smul_smul]
          | add _ _ ihy₁ ihy₂ => rw [lie_add, map_add, map_add, lie_add, ihy₁, ihy₂]
        | add _ _ ihx₁ ihx₂ => rw [add_lie, map_add, map_add, add_lie, ihx₁, ihx₂] }
  have hex_tmul : ∀ z : K ⊗[R] L_bar,
      ∃ a : R, a ≠ 0 ∧ ∃ w : L_bar, (algebraMap R K a) • z = (1 : K) ⊗ₜ[R] w := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul c w =>
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) c
      have hb0 : (b : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
      have hbK := (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hb0
      refine ⟨b, hb0, a • w, ?_⟩
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_div_cancel₀ _ hbK,
        Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    | add _ _ ih₁ ih₂ =>
      obtain ⟨a₁, ha₁, w₁, hw₁⟩ := ih₁; obtain ⟨a₂, ha₂, w₂, hw₂⟩ := ih₂
      refine ⟨a₁ * a₂, mul_ne_zero ha₁ ha₂, a₂ • w₁ + a₁ • w₂, ?_⟩
      have htmul_smul : ∀ (a : R) (w : L_bar),
          (1 : K) ⊗ₜ[R] (a • w) = (algebraMap R K a) • ((1 : K) ⊗ₜ[R] w) := fun a w ↦ by
        rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', IsScalarTower.algebraMap_smul]
      rw [map_mul, smul_add, mul_comm (algebraMap R K a₁), mul_smul, hw₁,
        mul_comm (algebraMap R K a₂), mul_smul, hw₂, TensorProduct.tmul_add,
        ← htmul_smul, ← htmul_smul]
  have he_K_inj : Function.Injective e_K_hom := by
    rw [← LieHom.coe_toLinearMap, ← LinearMap.ker_eq_bot, eq_bot_iff]; intro z hz
    obtain ⟨a, ha, w, haw⟩ := hex_tmul z
    have happ := congrArg e_K_lin haw; have hz0 : e_K_lin z = 0 := hz
    rw [map_smul, hz0, smul_zero] at happ
    have hw0 : w = 0 := Subtype.ext <| by
      change (0 : L'_K) = (1 : K) • (w : L'_K) at happ; rw [one_smul] at happ; exact happ.symm
    rw [hw0, TensorProduct.tmul_zero] at haw
    exact (smul_eq_zero.mp haw).resolve_left
      ((map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr ha)
  have he_K_surj : Function.Surjective e_K_hom := by
    rw [← LieHom.coe_toLinearMap, ← LinearMap.range_eq_top, eq_top_iff, ← hspan_L_bar,
      Submodule.span_le]
    exact fun x hx ↦ ⟨(1 : K) ⊗ₜ[R] ⟨x, hx⟩, one_smul K x⟩
  let equiv_K : (K ⊗[R] L_bar) ≃ₗ⁅K⁆ L'_K := LieEquiv.ofBijective e_K_hom ⟨he_K_inj, he_K_surj⟩
  have hnil_eq_N_bar : TauCeti.LieAlgebra.nilradical R L_bar = N_bar_I := by
    apply le_antisymm
    · intro w hw
      have hw_K : (w : L'_K) ∈ TauCeti.LieAlgebra.nilradical K L'_K := by
        rw [← TauCeti.LieAlgebra.nilradical_map_equiv K (K ⊗[R] L_bar) equiv_K]
        exact (one_smul K (w : L'_K) : equiv_K ((1 : K) ⊗ₜ[R] w) = (w : L'_K)) ▸
          LieIdeal.mem_map (f := equiv_K.toLieHom)
            ((one_tmul_mem_nilradical_fractionRing_iff w).mpr hw)
      obtain ⟨n, hn, s, hs, hns⟩ :=
        Submodule.mem_sup.mp (hCompl_bar.sup_eq_top ▸ Submodule.mem_top (x := w))
      have hs0 : s = 0 := Subtype.ext (Submodule.disjoint_def.mp hCompl_K.disjoint (s : L'_K)
        ((eq_sub_of_add_eq' (congrArg Subtype.val hns)).symm ▸
          (TauCeti.LieAlgebra.nilradical K L'_K).sub_mem hw_K (hN_bar_le_nilK hn)) (hS_bar_le hs))
      rw [hs0, add_zero] at hns; exact hns ▸ hn
    · refine LieIdeal.le_nilradical R L_bar N_bar_I ?_
      let inclN : N_bar_I →ₗ⁅ℤ⁆ ↥(TauCeti.LieAlgebra.nilradical K L'_K) :=
        { toFun := fun w ↦ ⟨(w.1 : L'_K), hN_bar_le_nilK w.2⟩,
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, map_lie' := fun {_ _} ↦ rfl }
      exact Function.Injective.lieAlgebra_isNilpotent (f := inclN) fun _ _ hw ↦ Subtype.ext
        (Subtype.ext (congrArg (fun z : ↥(TauCeti.LieAlgebra.nilradical K L'_K) ↦ (z : L'_K)) hw))
  have hnil_pres : ∀ x ∈ TauCeti.LieAlgebra.nilradical R L,
      ι x ∈ TauCeti.LieAlgebra.nilradical R L_bar := fun x hx ↦
    hnil_eq_N_bar ▸ hNLat_le_N_bar (hNr_ge ⟨x, hx, rfl⟩)
  have hrank_bar : Module.finrank R (TauCeti.LieAlgebra.nilradical R L_bar) =
      Module.finrank R (LieAlgebra.radical R L) := by
    rw [finrank_nilradical_eq_fractionRing R L_bar, finrank_radical_eq_fractionRing R L]
    change Module.finrank K ↥(TauCeti.LieAlgebra.nilradical K (K ⊗[R] L_bar)).toSubmodule =
      Module.finrank K (LieAlgebra.radical K L_K)
    rw [← hrank_K]
    have hmap_equiv := TauCeti.LieAlgebra.nilradical_map_equiv K (K ⊗[R] L_bar) equiv_K
    have hmap_sub : (TauCeti.LieAlgebra.nilradical K (K ⊗[R] L_bar)).toSubmodule.map
        equiv_K.toLinearEquiv.toLinearMap = (TauCeti.LieAlgebra.nilradical K L'_K).toSubmodule := by
      rw [← hmap_equiv, LieIdeal.coe_map_of_surjective equiv_K.surjective]; rfl
    change Module.finrank K ↥(TauCeti.LieAlgebra.nilradical K (K ⊗[R] L_bar)).toSubmodule =
      Module.finrank K ↥(TauCeti.LieAlgebra.nilradical K L'_K).toSubmodule
    rw [← hmap_sub]
    exact (Submodule.equivMapOfInjective equiv_K.toLinearEquiv.toLinearMap equiv_K.injective
      _).finrank_eq
  exact ⟨L_bar, inferInstance, inferInstance, hL_bar_free, hL_bar_fin, ι, hι_inj,
    (isSplittable_def _ _).mpr ⟨S_bar_sub, hnil_eq_N_bar ▸ hCompl_bar⟩, hnil_pres,
    by rintro _ ⟨x, hx, rfl⟩; exact hnil_pres x hx, hrank_bar⟩

/-- Semidirect-sum form of the embedding theorem over a characteristic-zero principal ideal domain:
every `R`-Lie lattice `L` embeds into an `R`-Lie lattice `L'` isomorphic to
`↥(nilradical R L') ⋊⁅(LieIdeal.ad (nilradical R L')).comp S.incl⁆ ↥S`, preserving the nilpotent
radical and satisfying `finrank R (nilradical R L') = finrank R (radical R L)`. -/
theorem pid_embedding_semiDirect (R : Type u) (L : Type v)
    [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [CharZero R]
    [LieRing L] [LieAlgebra R L] [Module.Free R L] [Module.Finite R L] :
    ∃ (L' : Type (max u v)) (_ : LieRing L') (_ : LieAlgebra R L')
      (_ : Module.Free R L') (_ : Module.Finite R L')
      (S : LieSubalgebra R L') (ι : L →ₗ⁅R⁆ L')
      (e : (↥(TauCeti.LieAlgebra.nilradical R L') ⋊⁅(LieIdeal.ad
        (TauCeti.LieAlgebra.nilradical R L')).comp S.incl⁆ ↥S) ≃ₗ⁅R⁆ L'),
      Function.Injective ι ∧
      (∀ x ∈ TauCeti.LieAlgebra.nilradical R L, ι x ∈ TauCeti.LieAlgebra.nilradical R L') ∧
      Module.finrank R (TauCeti.LieAlgebra.nilradical R L') =
        Module.finrank R (LieAlgebra.radical R L) ∧
      (∀ n : TauCeti.LieAlgebra.nilradical R L', e (LieAlgebra.SemiDirectSum.inl _ n) = n) ∧
      (∀ s : S, e (LieAlgebra.SemiDirectSum.inr _ s) = s) := by
  obtain ⟨L', _, _, _, _, ι, hι_inj, hsplit, hnil_pres, _, hrank⟩ := pid_embedding_splittable R L
  obtain ⟨S, e, he_inl, he_inr⟩ := exists_semiDirectSumEquiv_of_isSplittable hsplit
  exact ⟨L', inferInstance, inferInstance, inferInstance, inferInstance, S, ι, e,
    hι_inj, hnil_pres, hrank, he_inl, he_inr⟩

end PIDEmbedding

end Papers.arxiv_2310_09867
