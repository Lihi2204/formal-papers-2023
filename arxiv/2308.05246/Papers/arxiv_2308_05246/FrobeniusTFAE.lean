module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Asrorov, U. Bekbaev, I. Rakhimov,
   "Classification of Frobenius algebra structures on two-dimensional vector space over any base
   field", arXiv:2308.05246, https://arxiv.org/abs/2308.05246. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.TwoDimAlgebra.Basic
public import PaperLib.RingTheory.QuasiFrobenius.Annihilator
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Papers.arxiv_2308_05246.CanonicalModels
public import Papers.arxiv_2308_05246.Defs
public import TauCeti.Algebra.Algebra.Frobenius.Basic

import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE
import TauCeti.Algebra.Algebra.Frobenius.DivisionRing
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.Semisimple.SimpleArtinian

/-!
# Characterizations of Finite-Dimensional Frobenius Algebras and Frobenius Pairs

Equivalence of the four characterizations of finite-dimensional unital Frobenius algebras over a
field (`frobenius_tfae`), bijectivity (`injective`, `surjective`) and invariance of associative
Frobenius pairs under pair isomorphism (`FrobeniusPairEquiv.isFrobeniusPair_congr`), and the
non-unital `A_3(1, 0, 0)` counterexample (`algA3_100_isFrobeniusPair`,
`algA3_100_nonunital_fails_annihilator_duality`) from `main.tex`
Section 2 (`theor`, `de`), proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2308_05246

open scoped Matrix
open TwoDimAlgebra TwoDimAlgebra.StructMatrix

section FrobeniusTFAE
variable {F A : Type*} [Field F] [Ring A] [Algebra F A]

private theorem finrank_left_restrict (L : Submodule A A) :
    Module.finrank F L = Module.finrank F (L.restrictScalars F) := LinearEquiv.finrank_eq
  { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩, left_inv := fun _ ↦ rfl,
    right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
private theorem finrank_right_restrict (R : Submodule Aᵐᵒᵖ A) :
    Module.finrank F R = Module.finrank F (R.restrictScalars F) := LinearEquiv.finrank_eq
  { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩, left_inv := fun _ ↦ rfl,
    right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private theorem bilinear_to_annihilator [FiniteDimensional F A]
    (hσ : ∃ σ : LinearMap.BilinForm F A,
      σ.Nondegenerate ∧ ∀ x y z : A, σ (x * y) z = σ x (y * z)) :
    (∀ L : Ideal A, Ring.leftAnnihilator (Ring.rightAnnihilator (L : Set A) : Set A) = L ∧
        Module.finrank F (Ring.rightAnnihilator (L : Set A)) + Module.finrank F L =
          Module.finrank F A) ∧
      (∀ R : Submodule Aᵐᵒᵖ A,
        Ring.rightAnnihilator (Ring.leftAnnihilator (R : Set A) : Set A) = R ∧
        Module.finrank F (Ring.leftAnnihilator (R : Set A)) + Module.finrank F R =
          Module.finrank F A) := by
  rcases hσ with ⟨σ, hnd, hass⟩
  have hr_dim (L : Ideal A) :
      Module.finrank F (Ring.rightAnnihilator (L : Set A)) + Module.finrank F L =
        Module.finrank F A := by
    let e := LinearMap.BilinForm.toDual σ.flip hnd.flip
    have heq : (Ring.rightAnnihilator (L : Set A)).restrictScalars F =
        (L.restrictScalars F).dualAnnihilator.comap e.toLinearMap := by
      ext x; rw [Submodule.restrictScalars_mem, Ring.mem_rightAnnihilator, Submodule.mem_comap,
        Submodule.mem_dualAnnihilator]
      refine ⟨fun hx y hy ↦ ?_, fun hx y hy ↦ hnd.2 _ fun z ↦ ?_⟩
      · change σ y x = 0; rw [← mul_one x, ← hass, hx y hy, map_zero, LinearMap.zero_apply]
      · rw [← hass]; exact hx (z * y) (L.smul_mem z hy)
    rw [finrank_right_restrict, heq, (e.ofSubmodule' _).finrank_eq, finrank_left_restrict,
      add_comm]
    exact Subspace.finrank_add_finrank_dualAnnihilator_eq (L.restrictScalars F)
  have hl_dim (R : Submodule Aᵐᵒᵖ A) :
      Module.finrank F (Ring.leftAnnihilator (R : Set A)) + Module.finrank F R =
        Module.finrank F A := by
    let e := LinearMap.BilinForm.toDual σ hnd
    have heq : (Ring.leftAnnihilator (R : Set A)).restrictScalars F =
        (R.restrictScalars F).dualAnnihilator.comap e.toLinearMap := by
      ext x; rw [Submodule.restrictScalars_mem, Ring.mem_leftAnnihilator, Submodule.mem_comap,
        Submodule.mem_dualAnnihilator]
      refine ⟨fun hx y hy ↦ ?_, fun hx y hy ↦ hnd.1 _ fun z ↦ ?_⟩
      · change σ x y = 0; rw [← one_mul x, hass, hx y hy, map_zero]
      · rw [hass]; exact hx (y * z) (R.smul_mem (MulOpposite.op z) hy)
    rw [finrank_left_restrict, heq, (e.ofSubmodule' _).finrank_eq, finrank_right_restrict,
      add_comm]
    exact Subspace.finrank_add_finrank_dualAnnihilator_eq (R.restrictScalars F)
  refine ⟨fun L ↦ ⟨?_, hr_dim L⟩, fun R ↦ ⟨?_, hl_dim R⟩⟩
  · have hle : L.restrictScalars F ≤
        (Ring.leftAnnihilator (Ring.rightAnnihilator (L : Set A) : Set A)).restrictScalars F :=
      Ring.le_leftAnnihilator_rightAnnihilator L
    have h1 := hl_dim (Ring.rightAnnihilator (L : Set A)); have h2 := hr_dim L
    rw [finrank_left_restrict, finrank_right_restrict] at h1
    rw [finrank_right_restrict, finrank_left_restrict] at h2
    exact (Submodule.restrictScalars_injective F A A
      (Submodule.eq_of_le_of_finrank_eq hle (by omega))).symm
  · have hle : R.restrictScalars F ≤
        (Ring.rightAnnihilator (Ring.leftAnnihilator (R : Set A) : Set A)).restrictScalars F :=
      Ring.le_rightAnnihilator_leftAnnihilator R
    have h1 := hr_dim (Ring.leftAnnihilator (R : Set A)); have h2 := hl_dim R
    rw [finrank_right_restrict, finrank_left_restrict] at h1
    rw [finrank_left_restrict, finrank_right_restrict] at h2
    exact (Submodule.restrictScalars_injective F Aᵐᵒᵖ A
      (Submodule.eq_of_le_of_finrank_eq hle (by omega))).symm

private theorem no_ideal_in_ker_to_bilinear
    (hφ : ∃ φ : A →ₗ[F] F,
      (∀ I : Submodule A A, (I : Set A) ⊆ LinearMap.ker φ → I = ⊥) ∧
      (∀ J : Submodule Aᵐᵒᵖ A, (J : Set A) ⊆ LinearMap.ker φ → J = ⊥)) :
    ∃ σ : LinearMap.BilinForm F A,
      σ.Nondegenerate ∧ ∀ x y z : A, σ (x * y) z = σ x (y * z) := by
  rcases hφ with ⟨φ, hL, hR⟩
  refine ⟨(LinearMap.mul F A).compr₂ φ, ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩, fun _ _ _ ↦ by
    simp [mul_assoc]⟩
  · have hsub : (Submodule.span Aᵐᵒᵖ {x} : Set A) ⊆ LinearMap.ker φ := fun z hz ↦ by
      rcases Submodule.mem_span_singleton.mp hz with ⟨r, rfl⟩; simpa using hx r.unop
    exact (Submodule.mem_bot Aᵐᵒᵖ).mp
      (hR (Submodule.span Aᵐᵒᵖ {x}) hsub ▸ Submodule.subset_span (Set.mem_singleton x))
  · have hsub : (Submodule.span A {y} : Set A) ⊆ LinearMap.ker φ := fun z hz ↦ by
      rcases Submodule.mem_span_singleton.mp hz with ⟨r, rfl⟩; simpa using hy r
    exact (Submodule.mem_bot A).mp
      (hL (Submodule.span A {y}) hsub ▸ Submodule.subset_span (Set.mem_singleton y))

private theorem exists_minimal_left_ideal [FiniteDimensional F A]
    (I : Submodule A A) (hI : I ≠ ⊥) :
    ∃ M : Submodule A A, M ≠ ⊥ ∧ M ≤ I ∧ ∀ M' : Submodule A A, M' ≠ ⊥ → M' ≤ M → M' = M := by
  classical
  have hex : ∃ d, ∃ M : Submodule A A, M ≠ ⊥ ∧ M ≤ I ∧ Module.finrank F M = d :=
    ⟨Module.finrank F I, I, hI, le_rfl, rfl⟩
  obtain ⟨M, hM0, hMI, hMd⟩ := Nat.find_spec hex
  refine ⟨M, hM0, hMI, fun M' hM'0 hM'M ↦ ?_⟩
  have hle := Submodule.finrank_mono (show M'.restrictScalars F ≤ M.restrictScalars F from hM'M)
  have hge :
      Module.finrank F (M.restrictScalars F) ≤ Module.finrank F (M'.restrictScalars F) := by
    rw [← finrank_left_restrict M, ← finrank_left_restrict M', hMd]
    exact Nat.find_min' hex ⟨M', hM'0, hM'M.trans hMI, rfl⟩
  exact Submodule.restrictScalars_injective F A A (Submodule.eq_of_le_of_finrank_eq
    (show M'.restrictScalars F ≤ M.restrictScalars F from hM'M) (by omega))

private theorem exists_minimal_right_ideal [FiniteDimensional F A]
    (R : Submodule Aᵐᵒᵖ A) (hR : R ≠ ⊥) :
    ∃ N : Submodule Aᵐᵒᵖ A,
      N ≠ ⊥ ∧ N ≤ R ∧ ∀ N' : Submodule Aᵐᵒᵖ A, N' ≠ ⊥ → N' ≤ N → N' = N := by
  classical
  have hex : ∃ d, ∃ N : Submodule Aᵐᵒᵖ A, N ≠ ⊥ ∧ N ≤ R ∧ Module.finrank F N = d :=
    ⟨Module.finrank F R, R, hR, le_rfl, rfl⟩
  obtain ⟨N, hN0, hNR, hNd⟩ := Nat.find_spec hex
  refine ⟨N, hN0, hNR, fun N' hN'0 hN'N ↦ ?_⟩
  have hle := Submodule.finrank_mono (show N'.restrictScalars F ≤ N.restrictScalars F from hN'N)
  have hge :
      Module.finrank F (N.restrictScalars F) ≤ Module.finrank F (N'.restrictScalars F) := by
    rw [← finrank_right_restrict N, ← finrank_right_restrict N', hNd]
    exact Nat.find_min' hex ⟨N', hN'0, hN'N.trans hNR, rfl⟩
  exact Submodule.restrictScalars_injective F Aᵐᵒᵖ A (Submodule.eq_of_le_of_finrank_eq
    (show N'.restrictScalars F ≤ N.restrictScalars F from hN'N) (by omega))

private theorem jacobson_mul_eq_zero_of_minimal_left (M : Submodule A A)
    (hmin : ∀ M' : Submodule A A, M' ≠ ⊥ → M' ≤ M → M' = M)
    {j m : A} (hj : j ∈ Ring.jacobson A) (hm : m ∈ M) : j * m = 0 := by
  by_contra hjm; let N : Submodule A A := Submodule.span A {j * m}
  have hN0 : N ≠ ⊥ := fun hbot ↦
    hjm ((Submodule.mem_bot A).mp (hbot ▸ Submodule.subset_span (Set.mem_singleton _)))
  have hmN : m ∈ N := (hmin N hN0 ((Submodule.span_singleton_le_iff_mem _ _).mpr
    (M.smul_mem j hm))).symm ▸ hm
  rcases Submodule.mem_span_singleton.mp hmN with ⟨a, ha⟩
  rcases (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hj) (-a) with ⟨u, hu⟩
  have hzero : (u : A) * m = 0 := by
    rw [hu]; simp only [smul_eq_mul] at ha
    calc (1 + (-a) * j) * m = m - a * (j * m) := by noncomm_ring
      _ = 0 := by rw [ha, sub_self]
  exact hjm (by simp [show m = 0 by simpa [← mul_assoc] using congrArg (u⁻¹.1 * ·) hzero])

private theorem mul_jacobson_eq_zero_of_minimal_right (N : Submodule Aᵐᵒᵖ A)
    (hmin : ∀ N' : Submodule Aᵐᵒᵖ A, N' ≠ ⊥ → N' ≤ N → N' = N)
    {j n : A} (hj : j ∈ Ring.jacobson A) (hn : n ∈ N) : n * j = 0 := by
  by_contra hnj; let N' : Submodule Aᵐᵒᵖ A := Submodule.span Aᵐᵒᵖ {n * j}
  have hN'0 : N' ≠ ⊥ := fun hbot ↦
    hnj ((Submodule.mem_bot Aᵐᵒᵖ).mp (hbot ▸ Submodule.subset_span (Set.mem_singleton _)))
  have hnN' : n ∈ N' := (hmin N' hN'0 ((Submodule.span_singleton_le_iff_mem _ _).mpr
    (N.smul_mem (MulOpposite.op j) hn))).symm ▸ hn
  rcases Submodule.mem_span_singleton.mp hnN' with ⟨a, ha⟩
  rcases (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp hj) (-a.unop) with ⟨u, hu⟩
  have hzero : n * (u : A) = 0 := by
    rw [hu]; change (n * j) * a.unop = n at ha
    calc n * (1 + j * (-a.unop)) = n - (n * j) * a.unop := by noncomm_ring
      _ = 0 := by rw [ha, sub_self]
  exact hnj (by simp [show n = 0 by simpa [mul_assoc] using congrArg (· * u⁻¹.1) hzero])

private theorem ker_surj_ringHom_pi_simple {n : ℕ} {B : Fin n → Type*} {S : Type*}
    [∀ j, Ring (B j)] [∀ j, IsSimpleRing (B j)] [Ring S] [IsSimpleRing S] [Nontrivial S]
    (g : (∀ j, B j) →+* S) (hg : Function.Surjective g) :
    ∃ j₀ : Fin n, RingHom.ker g = RingHom.ker (Pi.evalRingHom B j₀) := by
  classical
  have hps (j : Fin n) (a b : B j) : Pi.single j (a * b) = Pi.single j a * Pi.single j b := by
    ext i; by_cases hi : i = j
    · subst hi; simp
    · simp [Pi.single_eq_of_ne hi]
  have hidem (j : Fin n) : g (Pi.single j 1) = 0 ∨ g (Pi.single j 1) = 1 := by
    let c := g (Pi.single j 1)
    have hcent (s : S) : s * c = c * s := by
      rcases hg s with ⟨x, rfl⟩; rw [← map_mul, ← map_mul]; congr 1; ext i
      by_cases hi : i = j
      · subst hi; simp
      · simp [Pi.single_eq_of_ne hi]
    have hmul : c * c = c := by rw [← map_mul, ← hps, one_mul]
    let I : Ideal S := Submodule.span S {c}
    have hI2 : I.IsTwoSided := ⟨fun {x} b hx ↦ by
      rcases Submodule.mem_span_singleton.mp hx with ⟨r, hr⟩
      refine Submodule.mem_span_singleton.mpr ⟨r * b, ?_⟩; change (r * b) * c = x * b
      rw [mul_assoc, hcent b, ← mul_assoc, show r * c = r • c from rfl, hr]⟩
    rcases (isSimpleRing_iff_isTwoSided_imp.mp ‹IsSimpleRing S›).2 I hI2 with hbot | htop
    · left; exact (Submodule.mem_bot S).mp (hbot ▸ Submodule.subset_span (Set.mem_singleton c))
    · right; rcases Submodule.mem_span_singleton.mp (htop ▸ Submodule.mem_top) with ⟨r, hr⟩
      simp only [smul_eq_mul] at hr
      calc c = (r * c) * c := by rw [hr, one_mul]
        _ = 1 := by rw [mul_assoc, hmul, hr]
  have hsum : (∑ j : Fin n, g (Pi.single j (1 : B j))) = 1 := by
    rw [← map_sum]; convert map_one g; ext i; simp [Finset.sum_apply]
  obtain ⟨j₀, hj₀ne⟩ : ∃ j₀ : Fin n, g (Pi.single j₀ (1 : B j₀)) ≠ 0 := by
    by_contra hnone; push Not at hnone
    exact zero_ne_one (Finset.sum_eq_zero (fun j _ ↦ hnone j) ▸ hsum)
  have hj₀ : g (Pi.single j₀ (1 : B j₀)) = 1 := (hidem j₀).resolve_left hj₀ne
  let φ' : B j₀ →+* S :=
    { toFun := fun b ↦ g (Pi.single j₀ b), map_one' := hj₀, map_zero' := by simp,
      map_add' := fun a b ↦ by rw [Pi.single_add, map_add],
      map_mul' := fun a b ↦ by rw [hps, map_mul] }
  have hinj : Function.Injective φ' := by
    rw [RingHom.injective_iff_ker_eq_bot]
    have _ : IsSimpleRing (B j₀) := inferInstance
    rcases (isSimpleRing_iff_isTwoSided_imp.mp inferInstance).2 (RingHom.ker φ')
      inferInstance with h | h
    · exact h
    · exfalso; have h1 : (1 : B j₀) ∈ RingHom.ker φ' := h ▸ Submodule.mem_top
      rw [RingHom.mem_ker, map_one] at h1; exact one_ne_zero h1
  refine ⟨j₀, ?_⟩; ext x; rw [RingHom.mem_ker, RingHom.mem_ker, Pi.evalRingHom_apply]
  have hpx : Pi.single j₀ (1 : B j₀) * x = Pi.single j₀ (x j₀) := by
    ext i; by_cases hi : i = j₀
    · subst hi; simp
    · simp [Pi.single_eq_of_ne hi]
  rw [show g x = φ' (x j₀) by
    calc g x = g (Pi.single j₀ (1 : B j₀)) * g x := by rw [hj₀, one_mul]
      _ = φ' (x j₀) := by rw [← map_mul, hpx]; rfl, ← map_zero φ', hinj.eq_iff]

private structure BlockLeftMod (U : Type*) where
  val : U

private theorem annihilatorBlockLeftEquiv {B : Type*} [FiniteDimensional F A] [Ring B]
    [Algebra F B] [IsSimpleRing B] [FiniteDimensional F B] (π : A →ₐ[F] B)
    (hπ : Function.Surjective π) (U : Submodule A A)
    (hU : ∀ m ∈ RingHom.ker π.toRingHom, ∀ u ∈ U, m * u = 0)
    (hdim : Module.finrank F U = Module.finrank F B) :
    ∃ ψ : B ≃ₗ[F] U, ∀ (a : A) (b : B), (ψ (π a * b)).1 = a * (ψ b).1 := by
  classical
  let _ : Zero (BlockLeftMod U) := ⟨⟨0⟩⟩; let _ : Neg (BlockLeftMod U) := ⟨fun x ↦ ⟨-x.val⟩⟩
  let _ : Add (BlockLeftMod U) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
  let _ : Sub (BlockLeftMod U) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
  let _ : SMul ℕ (BlockLeftMod U) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
  let _ : SMul ℤ (BlockLeftMod U) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
  let _ : SMul F (BlockLeftMod U) := ⟨fun c x ↦ ⟨c • x.val⟩⟩
  have hval_inj : Function.Injective (@BlockLeftMod.val U) :=
    fun ⟨_⟩ ⟨_⟩ ↦ congrArg BlockLeftMod.mk
  let _ : AddCommGroup (BlockLeftMod U) := Function.Injective.addCommGroup BlockLeftMod.val
    hval_inj rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  let _ : Module F (BlockLeftMod U) := Function.Injective.module F
    ⟨⟨BlockLeftMod.val, rfl⟩, fun _ _ ↦ rfl⟩ hval_inj (fun _ _ ↦ rfl)
  have hsmul_eq {a₁ a₂ : A} (ha : π a₁ = π a₂) (u : U) : a₁ • u = a₂ • u := by
    ext; have hz := hU (a₁ - a₂) (by simp [RingHom.mem_ker, ha]) u.1 u.2
    rwa [sub_mul, sub_eq_zero] at hz
  let _ : SMul B (BlockLeftMod U) := ⟨fun b x ↦ ⟨(hπ b).choose • x.val⟩⟩
  let _ : Module B (BlockLeftMod U) :=
    { one_smul := fun ⟨v⟩ ↦ congrArg BlockLeftMod.mk <| by
        rw [hsmul_eq (a₂ := 1) (by rw [(hπ 1).choose_spec, map_one]) v, one_smul]
      mul_smul := fun b₁ b₂ ⟨v⟩ ↦ congrArg BlockLeftMod.mk <| by
        change (hπ (b₁ * b₂)).choose • v = (hπ b₁).choose • ((hπ b₂).choose • v)
        rw [hsmul_eq (a₂ := (hπ b₁).choose * (hπ b₂).choose) (by
          rw [(hπ (b₁ * b₂)).choose_spec, map_mul, (hπ b₁).choose_spec, (hπ b₂).choose_spec]) v,
          mul_smul]
      smul_zero := fun _ ↦ congrArg BlockLeftMod.mk (smul_zero _)
      smul_add := fun _ x y ↦ congrArg BlockLeftMod.mk (smul_add _ x.val y.val)
      add_smul := fun b₁ b₂ ⟨v⟩ ↦ congrArg BlockLeftMod.mk <| by
        change (hπ (b₁ + b₂)).choose • v = (hπ b₁).choose • v + (hπ b₂).choose • v
        rw [hsmul_eq (a₂ := (hπ b₁).choose + (hπ b₂).choose) (by
          rw [(hπ (b₁ + b₂)).choose_spec, map_add, (hπ b₁).choose_spec, (hπ b₂).choose_spec]) v,
          add_smul]
      zero_smul := fun ⟨v⟩ ↦ congrArg BlockLeftMod.mk <| by
        rw [hsmul_eq (a₂ := 0) (by rw [(hπ 0).choose_spec, map_zero]) v, zero_smul] }
  let _ : IsScalarTower F B (BlockLeftMod U) :=
    { smul_assoc := fun c b ⟨v⟩ ↦ congrArg BlockLeftMod.mk <| by
        change (hπ (c • b)).choose • v = c • ((hπ b).choose • v)
        rw [hsmul_eq (a₂ := c • (hπ b).choose) (by
          rw [(hπ (c • b)).choose_spec, map_smul, (hπ b).choose_spec]) v, smul_assoc] }
  let eUF : BlockLeftMod U ≃ₗ[F] U :=
    { toFun := BlockLeftMod.val, invFun := BlockLeftMod.mk, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have _ : FiniteDimensional F (BlockLeftMod U) := eUF.symm.finiteDimensional
  obtain ⟨eB⟩ := IsSimpleRing.nonempty_linearEquiv_of_finrank_eq F (R := B)
    (M := B) (N := BlockLeftMod U) (by rw [eUF.finrank_eq, hdim])
  refine ⟨eB.restrictScalars F |>.trans eUF, fun a b ↦ ?_⟩
  change ((eB (π a • b)).val : A) = a * (eB b).val.1; rw [map_smul]
  exact congrArg Subtype.val (hsmul_eq (hπ (π a)).choose_spec (eB b).val)

private theorem traceFunctionalMatrix {D : Type*} [DivisionRing D] [Algebra F D] (d : ℕ) :
    ∃ f : Matrix (Fin d) (Fin d) D →ₗ[F] F,
      (∀ X, (∀ Y, f (Y * X) = 0) → X = 0) ∧ (∀ X, (∀ Y, f (X * Y) = 0) → X = 0) := by
  obtain ⟨s, hs⟩ := exists_ne (0 : D →ₗ[F] F)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : D, s x₀ ≠ 0 := by
    by_contra h; push Not at h; exact hs (LinearMap.ext h)
  let traceF : Matrix (Fin d) (Fin d) D →ₗ[F] D :=
    { toFun := Matrix.trace, map_add' := Matrix.trace_add,
      map_smul' := fun c X ↦ by simp [Matrix.trace, Finset.smul_sum] }
  refine ⟨s ∘ₗ traceF, fun X hX ↦ ?_, fun X hX ↦ ?_⟩
  · ext i j; by_contra hij; have hij' : X i j ≠ 0 := by simpa using hij
    have htr : (Matrix.single j i (x₀ * (X i j)⁻¹) * X).trace = x₀ := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb.symm])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp [hij', mul_assoc]
    exact hx₀ (htr ▸ show s (Matrix.single j i (x₀ * (X i j)⁻¹) * X).trace = 0 from hX _)
  · ext i j; by_contra hij; have hij' : X i j ≠ 0 := by simpa using hij
    have htr : (X * Matrix.single j i ((X i j)⁻¹ * x₀)).trace = x₀ := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single i (fun a _ ha ↦ by simp [ha.symm])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp [hij']
    exact hx₀ (htr ▸ show s (X * Matrix.single j i ((X i j)⁻¹ * x₀)).trace = 0 from hX _)

private theorem annihilator_to_no_ideal_in_ker [FiniteDimensional F A]
    (h4 : (∀ L : Ideal A, Ring.leftAnnihilator (Ring.rightAnnihilator (L : Set A) : Set A) = L ∧
        Module.finrank F (Ring.rightAnnihilator (L : Set A)) + Module.finrank F L =
          Module.finrank F A) ∧
      (∀ R : Submodule Aᵐᵒᵖ A,
        Ring.rightAnnihilator (Ring.leftAnnihilator (R : Set A) : Set A) = R ∧
        Module.finrank F (Ring.leftAnnihilator (R : Set A)) + Module.finrank F R =
          Module.finrank F A)) :
    ∃ φ : A →ₗ[F] F,
      (∀ I : Submodule A A, (I : Set A) ⊆ LinearMap.ker φ → I = ⊥) ∧
      (∀ J : Submodule Aᵐᵒᵖ A, (J : Set A) ⊆ LinearMap.ker φ → J = ⊥) := by
  classical
  by_cases hnt : Nontrivial A; swap
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact ⟨0, fun I _ ↦ Subsingleton.elim I ⊥, fun J _ ↦ Subsingleton.elim J ⊥⟩
  have hlr' := h4.1; have hrl' := h4.2
  have _ : IsArtinianRing A := IsArtinianRing.of_finite F A; let J : Ideal A := Ring.jacobson A
  let J_R : Submodule Aᵐᵒᵖ A :=
    { carrier := J, zero_mem' := J.zero_mem, add_mem' := J.add_mem,
      smul_mem' := fun a _ hx ↦ J.mul_mem_right a.unop hx }
  have _ : Module.Finite F (A ⧸ J) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ F J).toLinearMap Ideal.Quotient.mk_surjective
  obtain ⟨n, D, d, _, _, _, _, ⟨eB⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite F (A ⧸ J)
  let Bk (k : Fin n) : Type _ := Matrix (Fin (d k)) (Fin (d k)) (D k)
  let π (k : Fin n) : A →ₐ[F] Bk k :=
    (Pi.evalAlgHom F Bk k).comp (eB.toAlgHom.comp (Ideal.Quotient.mkₐ F J))
  have hπ_surj (k : Fin n) : Function.Surjective (π k) := fun b ↦ by
    obtain ⟨q, hq⟩ := eB.surjective (Function.update 0 k b)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨a, by change (eB (Ideal.Quotient.mk J a)) k = b; rw [hq, Function.update_self]⟩
  let Mk (k : Fin n) : Ideal A := RingHom.ker (π k).toRingHom
  have hJ_eq_iInf : J = ⨅ k : Fin n, Mk k := by
    ext x; simp only [Submodule.mem_iInf, Mk, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← eB.map_eq_zero_iff, funext_iff]; simp [π]
  let U (k : Fin n) : Submodule Aᵐᵒᵖ A := Ring.rightAnnihilator (Mk k : Set A)
  let U_L (k : Fin n) : Ideal A :=
    { carrier := U k, zero_mem' := (U k).zero_mem, add_mem' := (U k).add_mem,
      smul_mem' := fun a x hu ↦ Ring.mem_rightAnnihilator.mpr fun m hm ↦ by
        change m * (a * x) = 0; rw [← mul_assoc]
        exact Ring.mem_rightAnnihilator.mp hu (m * a) (Ideal.IsTwoSided.mul_mem_of_left a hm) }
  let U_F (k : Fin n) : Submodule F A := (U_L k).restrictScalars F
  have hS_R_eq : Ring.rightAnnihilator (J : Set A) = ⨆ k, U k := by
    rw [show J = ⨅ k, Ring.leftAnnihilator (U k : Set A) from
      hJ_eq_iInf.trans (iInf_congr fun k ↦ (hlr' (Mk k)).1.symm),
      ← Ring.leftAnnihilator_iSup, (hrl' (⨆ k, U k)).1]
  have hU_indep : iSupIndep U := by
    rw [iSupIndep_def]; intro k; rw [disjoint_iff]
    let Kneq : Ideal A := ⨅ j ≠ k, Mk j
    have hKsup : Mk k ⊔ Kneq = ⊤ := by
      obtain ⟨q, hq⟩ := eB.surjective (Pi.single k (1 : Bk k))
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      have ha_neq : a ∈ Kneq := by
        simp only [Kneq, Submodule.mem_iInf]; intro j hjk
        change (eB (Ideal.Quotient.mk J a)) j = 0; rw [hq, Pi.single_eq_of_ne hjk]
      have ha_k : 1 - a ∈ Mk k := by
        change (eB (1 - Ideal.Quotient.mk J a)) k = 0; rw [map_sub, map_one, hq]; simp
      rw [eq_top_iff]; intro x _; rw [show x = x * (1 - a) + x * a by noncomm_ring]
      exact Submodule.add_mem_sup ((Mk k).mul_mem_left x ha_k) (Kneq.smul_mem x ha_neq)
    have h1 : Kneq = Ring.leftAnnihilator ((⨆ j ≠ k, U j : Submodule Aᵐᵒᵖ A) : Set A) := by
      simp only [Kneq, Ring.leftAnnihilator_iSup]; refine iInf_congr fun j ↦ ?_
      by_cases hj : j = k
      · subst hj; simp only [ne_eq, not_true_eq_false, iInf_false]
      · simp only [ne_eq, hj, not_false_eq_true, iInf_pos]; exact (hlr' (Mk j)).1.symm
    rw [show (⨆ j ≠ k, U j : Submodule Aᵐᵒᵖ A) = Ring.rightAnnihilator (Kneq : Set A) by
        rw [h1, (hrl' (⨆ j ≠ k, U j)).1],
      ← Ring.rightAnnihilator_sup, hKsup, Ring.rightAnnihilator_top]
  have hU_F_indep : iSupIndep U_F :=
    (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero U_F).mpr fun s v hv hsum i hi ↦
      (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero U).mp hU_indep s v hv hsum i hi
  have hfin_U (k : Fin n) : Module.finrank F (U_L k) = Module.finrank F (Bk k) := by
    have h1 : Module.finrank F (U k) + Module.finrank F (Mk k) = Module.finrank F A :=
      (hlr' (Mk k)).2
    have h2 := LinearMap.finrank_range_add_finrank_ker (π k).toLinearMap
    rw [LinearMap.range_eq_top.mpr (hπ_surj k), finrank_top] at h2
    have hker : Module.finrank F (LinearMap.ker (π k).toLinearMap) = Module.finrank F (Mk k) := by
      rw [finrank_left_restrict]; rfl
    have hUeq : Module.finrank F (U_L k) = Module.finrank F (U k) := by
      rw [finrank_left_restrict, finrank_right_restrict]; rfl
    rw [hker] at h2; omega
  have _ : ∀ k, IsSimpleRing (Bk k) := fun _ ↦ inferInstance
  have _ : ∀ k, FiniteDimensional F (Bk k) := fun _ ↦ Module.Finite.matrix
  choose ψ hψ_left using fun k ↦ annihilatorBlockLeftEquiv (π k) (hπ_surj k) (U_L k)
    (fun _ hm _ hu ↦ Ring.mem_rightAnnihilator.mp hu _ hm) (hfin_U k)
  let mulU (k : Fin n) (u : U_L k) (a : A) : U_L k :=
    ⟨u.1 * a, (U k).smul_mem (MulOpposite.op a) u.2⟩
  let θ (k : Fin n) : A →ₐ[F] Bk k :=
    { toFun := fun a ↦ (ψ k).symm (mulU k (ψ k 1) a), map_one' := by simp [mulU]
      map_zero' := by simp [mulU]
      map_add' := fun a₁ a₂ ↦ by
        rw [show mulU k (ψ k 1) (a₁ + a₂) = mulU k (ψ k 1) a₁ + mulU k (ψ k 1) a₂ by
          ext; simp [mulU, mul_add], map_add]
      map_mul' := fun a₁ a₂ ↦ by
        have hright (b : Bk k) (x : A) :
            (ψ k b).1 * x = (ψ k (b * (ψ k).symm (mulU k (ψ k 1) x))).1 := by
          obtain ⟨a, rfl⟩ := hπ_surj k b
          rw [show (ψ k (π k a)).1 = a * (ψ k 1).1 by simpa using hψ_left k a 1, mul_assoc]
          simpa only [LinearEquiv.apply_symm_apply] using
            (hψ_left k a ((ψ k).symm (mulU k (ψ k 1) x))).symm
        apply (ψ k).injective; ext; simp only [mulU, LinearEquiv.apply_symm_apply, ← mul_assoc]
        simpa only [LinearEquiv.apply_symm_apply] using
          hright ((ψ k).symm (mulU k (ψ k 1) a₁)) a₂
      commutes' := fun c ↦ by
        rw [show mulU k (ψ k 1) (algebraMap F A c) = c • ψ k 1 by
          ext; simp [mulU, Algebra.commutes, Algebra.smul_def],
          map_smul, LinearEquiv.symm_apply_apply, Algebra.algebraMap_eq_smul_one] }
  have hθ_right (k : Fin n) (u : U_L k) (a : A) :
      u.1 * a = (ψ k ((ψ k).symm u * θ k a)).1 := by
    obtain ⟨c, hc⟩ := hπ_surj k ((ψ k).symm u)
    rw [show u = ψ k (π k c) by rw [hc, LinearEquiv.apply_symm_apply],
      LinearEquiv.symm_apply_apply, show (ψ k (π k c)).1 = c * (ψ k 1).1 by
        simpa using hψ_left k c 1, mul_assoc,
      show (ψ k 1).1 * a = (ψ k (θ k a)).1 from
        ((ψ k).apply_symm_apply (mulU k (ψ k 1) a) ▸ rfl), ← hψ_left k c (θ k a)]
  have hθ_ker (k : Fin n) (a : A) :
      a ∈ RingHom.ker (θ k).toRingHom ↔ a ∈ Ring.rightAnnihilator (U_L k : Set A) := by
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Ring.mem_rightAnnihilator]
    refine ⟨fun ha u hu ↦ by simpa [ha] using hθ_right k ⟨u, hu⟩ a, fun ha ↦ ?_⟩
    have h0 : mulU k (ψ k 1) a = 0 := Subtype.ext (ha (ψ k 1).1 (ψ k 1).2)
    change (ψ k).symm _ = 0; rw [h0, map_zero]
  have hker_dim (k : Fin n) : Module.finrank F (LinearMap.ker (θ k).toLinearMap) =
      Module.finrank F (Ring.rightAnnihilator (U_L k : Set A)) := by
    rw [finrank_right_restrict]; exact LinearEquiv.finrank_eq
      { toFun := fun x ↦ ⟨x.1, (hθ_ker k x.1).mp x.2⟩, left_inv := fun _ ↦ rfl,
        invFun := fun x ↦ ⟨x.1, (hθ_ker k x.1).mpr x.2⟩, right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hθ_surj (k : Fin n) : Function.Surjective (θ k) := by
    change Function.Surjective (θ k).toLinearMap; rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    have hrn := LinearMap.finrank_range_add_finrank_ker (θ k).toLinearMap
    have hdimU := (hlr' (U_L k)).2; have hUL := hfin_U k; have hkd := hker_dim k; omega
  have hθ_inj_ker {k₁ k₂ : Fin n} (hk : RingHom.ker (θ k₁).toRingHom =
      RingHom.ker (θ k₂).toRingHom) : k₁ = k₂ := by
    by_contra hne
    have hdisj : U_L k₁ ⊓ U_L k₂ = ⊥ := by
      ext x; have hd := Disjoint.eq_bot (hU_indep.pairwiseDisjoint hne)
      change x ∈ U k₁ ⊓ U k₂ ↔ x = 0; rw [hd]; exact Submodule.mem_bot Aᵐᵒᵖ
    have hle : LinearMap.ker (θ k₁).toLinearMap ≤
        (Ring.rightAnnihilator ((U_L k₁ ⊔ U_L k₂ : Ideal A) : Set A)).restrictScalars F :=
      fun a ha ↦ by
        rw [Submodule.restrictScalars_mem, Ring.mem_rightAnnihilator]; intro y hy
        have ha₁ : a ∈ RingHom.ker (θ k₁).toRingHom := ha
        rcases Submodule.mem_sup.mp hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
        rw [add_mul, Ring.mem_rightAnnihilator.mp ((hθ_ker k₁ a).mp ha₁) y₁ hy₁,
          Ring.mem_rightAnnihilator.mp ((hθ_ker k₂ a).mp (hk ▸ ha₁)) y₂ hy₂, add_zero]
    have hfin_le := Submodule.finrank_mono hle
    have hsum_dim : Module.finrank F ((U_L k₁ ⊔ U_L k₂ : Ideal A)) =
        Module.finrank F (U_L k₁) + Module.finrank F (U_L k₂) := by
      rw [finrank_left_restrict, finrank_left_restrict, finrank_left_restrict,
        show (U_L k₁ ⊔ U_L k₂).restrictScalars F = (U_L k₁).restrictScalars F ⊔
          (U_L k₂).restrictScalars F by ext; simp [Submodule.mem_sup]]
      have hinf_bot : (U_L k₁).restrictScalars F ⊓ (U_L k₂).restrictScalars F = ⊥ := by
        ext x; change x ∈ U_L k₁ ⊓ U_L k₂ ↔ x = 0; rw [hdisj]; exact Submodule.mem_bot A
      have hs := Submodule.finrank_sup_add_finrank_inf_eq
        ((U_L k₁).restrictScalars F) ((U_L k₂).restrictScalars F)
      rwa [hinf_bot, finrank_bot, add_zero] at hs
    have hpos : 0 < Module.finrank F (U_L k₂) := hfin_U k₂ ▸ Module.finrank_pos
    have h1 := (hlr' (U_L k₁)).2; have h2 := (hlr' (U_L k₁ ⊔ U_L k₂)).2
    rw [hker_dim k₁, ← finrank_right_restrict (Ring.rightAnnihilator _)] at hfin_le
    omega
  have hJ_le_ker (k : Fin n) : J ≤ RingHom.ker (θ k).toRingHom := by
    have _ : RingHomSurjective (θ k).toRingHom := ⟨hθ_surj k⟩
    have h := Ring.le_comap_jacobson (θ k).toRingHom
    rwa [IsSemisimpleRing.jacobson_eq_bot (Bk k), ← RingHom.ker_eq_comap_bot] at h
  have hker_match (k : Fin n) : ∃ σk : Fin n, RingHom.ker (θ k).toRingHom = Mk σk := by
    let g₁ : (A ⧸ J) →+* Bk k := Ideal.Quotient.lift J (θ k).toRingHom (hJ_le_ker k)
    let g : (∀ j, Bk j) →+* Bk k := g₁.comp eB.symm.toRingHom
    have hg₁ : Function.Surjective g₁ := fun y ↦ by
      obtain ⟨a, rfl⟩ := hθ_surj k y; exact ⟨Ideal.Quotient.mk J a, rfl⟩
    obtain ⟨j₀, hj₀⟩ := ker_surj_ringHom_pi_simple g (hg₁.comp eB.symm.surjective)
    refine ⟨j₀, ?_⟩; ext a
    have heq : θ k a = g (eB (Ideal.Quotient.mk J a)) := by
      change θ k a = g₁ (eB.symm (eB (Ideal.Quotient.mk J a))); simp [g₁]
    simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [show θ k a = 0 ↔ eB (Ideal.Quotient.mk J a) ∈ RingHom.ker g by simp [heq], hj₀]; rfl
  choose σ hσ using hker_match
  have hσ_inj : Function.Injective σ := fun _ _ hk ↦ hθ_inj_ker (by rw [hσ, hσ, hk])
  have hσ_surj : Function.Surjective σ := Finite.injective_iff_surjective.mp hσ_inj
  have hS_L_eq : Ring.leftAnnihilator (J_R : Set A) = ⨆ k, U_L k := by
    have hright : Ring.rightAnnihilator ((⨆ k, U_L k : Ideal A) : Set A) = J_R := by
      rw [Ring.rightAnnihilator_iSup]; ext a; rw [Submodule.mem_iInf]
      have h1 : (∀ k, a ∈ Ring.rightAnnihilator (U_L k : Set A)) ↔ ∀ k, a ∈ Mk (σ k) :=
        forall_congr' fun k ↦ by rw [← hθ_ker k a, hσ k]
      have h2 : (∀ k, a ∈ Mk (σ k)) ↔ ∀ j, a ∈ Mk j :=
        ⟨fun h j ↦ by obtain ⟨k, rfl⟩ := hσ_surj j; exact h k, fun h k ↦ h (σ k)⟩
      exact h1.trans (h2.trans ⟨fun h ↦ show a ∈ J_R from by
          change a ∈ J; rw [hJ_eq_iInf]; exact (Submodule.mem_iInf _).mpr h,
        fun h j ↦ (Submodule.mem_iInf _).mp (by rw [← hJ_eq_iInf]; exact h) j⟩)
    rw [← hright, (hlr' (⨆ k, U_L k)).1]
  have hU_set : ((⨆ k, U k : Submodule Aᵐᵒᵖ A) : Set A) =
      ((⨆ k, U_L k : Ideal A) : Set A) := by
    ext x; simp only [SetLike.mem_coe, Submodule.mem_iSup_iff_exists_finsupp]
    exact ⟨fun ⟨f, hf, h⟩ ↦ ⟨f, hf, h⟩, fun ⟨f, hf, h⟩ ↦ ⟨f, hf, h⟩⟩
  have hmin_left (M : Submodule A A) (hM0 : M ≠ ⊥)
      (hmin : ∀ M' : Submodule A A, M' ≠ ⊥ → M' ≤ M → M' = M) : ∃ k, M ≤ U_L k := by
    have hM_sup : M ≤ ⨆ k, U_L k := fun m hm ↦ SetLike.mem_coe.mp <| hU_set ▸ hS_R_eq ▸
      SetLike.mem_coe.mpr (Ring.mem_rightAnnihilator.mpr fun j hj ↦
        jacobson_mul_eq_zero_of_minimal_left M hmin hj hm)
    obtain ⟨m, hmM, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM0
    obtain ⟨f, hf, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp U_L m).mp (hM_sup hmM)
    obtain ⟨k₀, hk₀⟩ : ∃ k₀, f k₀ ≠ 0 := by
      by_contra hnone; push Not at hnone; apply hm0; rw [← hsum]; simp [Finsupp.sum, hnone]
    obtain ⟨q, hq⟩ := eB.surjective (Pi.single k₀ (1 : Bk k₀))
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hdm : d * m = f k₀ := by
      rw [← hsum, Finsupp.sum, Finset.mul_sum]
      calc ∑ k ∈ f.support, d * f k
          = ∑ k ∈ f.support, (if k = k₀ then f k else 0) := Finset.sum_congr rfl fun k _ ↦ by
              by_cases hk : k = k₀
              · subst hk
                have h1 : 1 - d ∈ Mk k := by
                  change (eB (1 - Ideal.Quotient.mk J d)) k = 0; rw [map_sub, map_one, hq]; simp
                have hz := Ring.mem_rightAnnihilator.mp (hf k) (1 - d) h1
                rw [sub_mul, one_mul, sub_eq_zero] at hz; simp [hz.symm]
              · have h0 : d ∈ Mk k := by
                  change (eB (Ideal.Quotient.mk J d)) k = 0; rw [hq, Pi.single_eq_of_ne hk]
                simp [hk, Ring.mem_rightAnnihilator.mp (hf k) d h0]
        _ = f k₀ := by
              by_cases hmem : k₀ ∈ f.support <;> simp [hmem, Finsupp.notMem_support_iff.mp]
    have hinf_ne : M ⊓ U_L k₀ ≠ ⊥ := fun hbot ↦ hk₀ <| hdm ▸ (Submodule.mem_bot A).mp
      (hbot ▸ ⟨M.smul_mem d hmM, hdm ▸ hf k₀⟩)
    exact ⟨k₀, (hmin (M ⊓ U_L k₀) hinf_ne inf_le_left) ▸ inf_le_right⟩
  have hmin_right (N : Submodule Aᵐᵒᵖ A) (hN0 : N ≠ ⊥)
      (hmin : ∀ N' : Submodule Aᵐᵒᵖ A, N' ≠ ⊥ → N' ≤ N → N' = N) : ∃ k, N ≤ U k := by
    have hN_sup : N ≤ ⨆ k, U k := fun n hn ↦ SetLike.mem_coe.mp <| hU_set.symm ▸ hS_L_eq ▸
      SetLike.mem_coe.mpr (Ring.mem_leftAnnihilator.mpr fun j hj ↦
        mul_jacobson_eq_zero_of_minimal_right N hmin hj hn)
    obtain ⟨n₀, hn₀N, hn₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN0
    obtain ⟨f, hf, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp U n₀).mp (hN_sup hn₀N)
    obtain ⟨k₀, hk₀⟩ : ∃ k₀, f k₀ ≠ 0 := by
      by_contra hnone; push Not at hnone; apply hn₀0; rw [← hsum]; simp [Finsupp.sum, hnone]
    obtain ⟨q, hq⟩ := eB.surjective (Pi.single (σ k₀) (1 : Bk (σ k₀)))
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hnc : n₀ * c = f k₀ := by
      rw [← hsum, Finsupp.sum, Finset.sum_mul]
      calc ∑ k ∈ f.support, f k * c
          = ∑ k ∈ f.support, (if k = k₀ then f k else 0) := Finset.sum_congr rfl fun k _ ↦ by
              by_cases hk : k = k₀
              · subst hk
                have h1 : 1 - c ∈ Mk (σ k) := by
                  change (eB (1 - Ideal.Quotient.mk J c)) (σ k) = 0
                  rw [map_sub, map_one, hq]; simp
                rw [← hσ k, hθ_ker k] at h1
                have hz := Ring.mem_rightAnnihilator.mp h1 (f k) (hf k)
                rw [mul_sub, mul_one, sub_eq_zero] at hz; simp [hz.symm]
              · have h0 : c ∈ Mk (σ k) := by
                  change (eB (Ideal.Quotient.mk J c)) (σ k) = 0
                  rw [hq, Pi.single_eq_of_ne (fun h ↦ hk (hσ_inj h))]
                rw [← hσ k, hθ_ker k] at h0
                simp [hk, Ring.mem_rightAnnihilator.mp h0 (f k) (hf k)]
        _ = f k₀ := by
              by_cases hmem : k₀ ∈ f.support <;> simp [hmem, Finsupp.notMem_support_iff.mp]
    have hinf_ne : N ⊓ U k₀ ≠ ⊥ := fun hbot ↦ hk₀ <| hnc ▸ (Submodule.mem_bot Aᵐᵒᵖ).mp
      (hbot ▸ ⟨N.smul_mem (MulOpposite.op c) hn₀N, hnc ▸ hf k₀⟩)
    exact ⟨k₀, (hmin (N ⊓ U k₀) hinf_ne inf_le_left) ▸ inf_le_right⟩
  choose fk hfk_left hfk_right using fun k ↦ traceFunctionalMatrix (F := F) (D := D k) (d k)
  let S_F : Submodule F A := ⨆ k, U_F k
  let φ_sum : (Π₀ k, U_F k) →ₗ[F] A := DFinsupp.lsum ℕ (fun k ↦ (U_F k).subtype)
  let e_sum : (Π₀ k, U_F k) ≃ₗ[F] S_F :=
    (LinearEquiv.ofInjective φ_sum hU_F_indep.dfinsupp_lsum_injective).trans
      (LinearEquiv.ofEq _ _ (Submodule.iSup_eq_range_dfinsupp_lsum U_F).symm)
  let mkU_L (k : Fin n) : U_F k →ₗ[F] U_L k :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let g_sum : (Π₀ k, U_F k) →ₗ[F] F :=
    DFinsupp.lsum ℕ (fun k ↦ fk k ∘ₗ (ψ k).symm.toLinearMap ∘ₗ mkU_L k)
  obtain ⟨lam, hlam⟩ := (g_sum ∘ₗ e_sum.symm.toLinearMap).exists_extend
  have hlam_apply (k : Fin n) (x : A) (hx : x ∈ U_L k) :
      lam x = fk k ((ψ k).symm ⟨x, hx⟩) := by
    have hxS : x ∈ S_F := le_iSup U_F k hx
    have hsymm : e_sum.symm ⟨x, hxS⟩ = DFinsupp.single k ⟨x, hx⟩ := by
      rw [LinearEquiv.symm_apply_eq]; ext; simp [e_sum, φ_sum]
    change lam (S_F.subtype ⟨x, hxS⟩) = _; rw [← LinearMap.comp_apply, hlam]
    simp [hsymm, g_sum, mkU_L]
  refine ⟨lam, fun I hI ↦ ?_, fun R hR ↦ ?_⟩
  · by_contra hI0
    obtain ⟨M, hM0, hMI, hmin⟩ := exists_minimal_left_ideal (F := F) I hI0
    obtain ⟨k, hMk⟩ := hmin_left M hM0 hmin
    obtain ⟨m, hmM, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM0
    have hmU : m ∈ U_L k := hMk hmM
    refine hm0 (congrArg Subtype.val ((ψ k).symm.map_eq_zero_iff.mp
      (hfk_left k ((ψ k).symm ⟨m, hmU⟩) fun Y ↦ ?_)))
    obtain ⟨a, rfl⟩ := hπ_surj k Y
    have ham : a * m ∈ M := M.smul_mem a hmM; have hamU : a * m ∈ U_L k := hMk ham
    have hker : lam (a * m) = 0 := hI (hMI ham)
    have hmul : (⟨a * m, hamU⟩ : U_L k) = ψ k (π k a * (ψ k).symm ⟨m, hmU⟩) := by
      ext; simpa using (hψ_left k a ((ψ k).symm ⟨m, hmU⟩)).symm
    rwa [hlam_apply k (a * m) hamU, hmul, LinearEquiv.symm_apply_apply] at hker
  · by_contra hR0
    obtain ⟨N, hN0, hNR, hmin⟩ := exists_minimal_right_ideal (F := F) R hR0
    obtain ⟨k, hNk⟩ := hmin_right N hN0 hmin
    obtain ⟨n₀, hn₀N, hn₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN0
    have hn₀U : n₀ ∈ U_L k := hNk hn₀N
    refine hn₀0 (congrArg Subtype.val ((ψ k).symm.map_eq_zero_iff.mp
      (hfk_right k ((ψ k).symm ⟨n₀, hn₀U⟩) fun Y ↦ ?_)))
    obtain ⟨a, rfl⟩ := hθ_surj k Y
    have hna : n₀ * a ∈ N := N.smul_mem (MulOpposite.op a) hn₀N
    have hnaU : n₀ * a ∈ U_L k := hNk hna; have hker : lam (n₀ * a) = 0 := hR (hNR hna)
    have hmul : (⟨n₀ * a, hnaU⟩ : U_L k) = ψ k ((ψ k).symm ⟨n₀, hn₀U⟩ * θ k a) := by
      ext; exact hθ_right k ⟨n₀, hn₀U⟩ a
    rwa [hlam_apply k (n₀ * a) hnaU, hmul, LinearEquiv.symm_apply_apply] at hker

/-- **Characterization of finite-dimensional Frobenius algebras.**
For a finite-dimensional unital associative algebra `A` over a field `F`, the following are
equivalent: (1) `A` is isomorphic as a right `A`-module to `Module.Dual F A`; (2) there exists a
nondegenerate `F`-bilinear form `σ` satisfying `σ (x * y) z = σ x (y * z)`; (3) there exists a
linear functional `φ : A →ₗ[F] F` whose kernel contains no nonzero left or right ideal; (4) left
and right annihilators are mutually inverse on all left and right ideals with complementary
`F`-dimensions. -/
theorem frobenius_tfae [FiniteDimensional F A] :
    List.TFAE
      [∃ e : A ≃ₗ[F] Module.Dual F A, ∀ a c : A, e (a * c) = DomMulAct.mk c • e a,
       ∃ σ : LinearMap.BilinForm F A, σ.Nondegenerate ∧ ∀ x y z : A, σ (x * y) z = σ x (y * z),
       ∃ φ : A →ₗ[F] F,
         (∀ I : Submodule A A, (I : Set A) ⊆ LinearMap.ker φ → I = ⊥) ∧
         (∀ J : Submodule Aᵐᵒᵖ A, (J : Set A) ⊆ LinearMap.ker φ → J = ⊥),
       (∀ L : Ideal A, Ring.leftAnnihilator (Ring.rightAnnihilator (L : Set A) : Set A) = L ∧
           Module.finrank F (Ring.rightAnnihilator (L : Set A)) + Module.finrank F L =
             Module.finrank F A) ∧
         (∀ R : Submodule Aᵐᵒᵖ A,
           Ring.rightAnnihilator (Ring.leftAnnihilator (R : Set A) : Set A) = R ∧
           Module.finrank F (Ring.leftAnnihilator (R : Set A)) + Module.finrank F R =
             Module.finrank F A)] := by
  tfae_have 1 ↔ 2 := by
    rw [← LinearMap.exists_isFrobeniusFunctional_iff]
    refine ⟨fun ⟨φ, hφ⟩ ↦ ⟨(LinearMap.mul F A).compr₂ φ,
        LinearMap.isFrobeniusFunctional_iff.mp hφ, fun x y z ↦ by simp [mul_assoc]⟩,
      fun ⟨σ, hnd, hass⟩ ↦ ⟨σ.flip 1, LinearMap.isFrobeniusFunctional_iff.mpr ⟨fun a ha ↦ ?_,
        fun b hb ↦ ?_⟩⟩⟩
    · exact hnd.1 a fun b ↦ by rw [← mul_one b, ← hass]; simpa using ha b
    · exact hnd.2 b fun a ↦ by rw [← mul_one b, ← hass]; simpa using hb a
  tfae_have 2 → 4 := bilinear_to_annihilator
  tfae_have 4 → 3 := annihilator_to_no_ideal_in_ker
  tfae_have 3 → 2 := no_ideal_in_ker_to_bilinear
  tfae_finish

/-- Equivalence between Frobenius functionals `φ : A →ₗ[F] F` and associative nondegenerate
bilinear forms on a finite-dimensional unital `F`-algebra `A`. -/
theorem exists_isFrobeniusFunctional_iff_exists_bilinForm [FiniteDimensional F A] :
    (∃ φ : A →ₗ[F] F, φ.IsFrobeniusFunctional) ↔
      ∃ σ : LinearMap.BilinForm F A,
        σ.Nondegenerate ∧ ∀ x y z : A, σ (x * y) z = σ x (y * z) :=
  LinearMap.exists_isFrobeniusFunctional_iff.trans (frobenius_tfae.out 1 2)
end FrobeniusTFAE

section FrobeniusPair
/-- A finite-dimensional unital algebra `A` over a field `F` is a Frobenius algebra iff it admits
some `σ` making `(A, σ)` a Frobenius pair. -/
theorem exists_isFrobeniusPair_iff_frobenius {F A : Type*} [Field F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] :
    (∃ σ : LinearMap.BilinForm F A, IsFrobeniusPair σ) ↔
      ∃ e : A ≃ₗ[F] Module.Dual F A, ∀ a c : A, e (a * c) = DomMulAct.mk c • e a := by
  simp only [isFrobeniusPair_iff_of_nonUnitalRing]; exact (frobenius_tfae.out 1 2).symm

namespace FrobeniusPairEquiv
variable {F A B : Type*} [CommRing F] [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing B]
  [Module F A] [Module F B] {σ : LinearMap.BilinForm F A} {τ : LinearMap.BilinForm F B}

/-- Every Frobenius pair isomorphism is injective. -/
theorem injective (e : σ ≃ₚ[F] τ) : Function.Injective e := EquivLike.injective e
/-- Every Frobenius pair isomorphism is surjective. -/
theorem surjective (e : σ ≃ₚ[F] τ) : Function.Surjective e := EquivLike.surjective e

private theorem isFrobeniusPair_mp (e : σ ≃ₚ[F] τ) (h : IsFrobeniusPair σ) :
    IsFrobeniusPair τ := by
  refine ⟨fun x y z ↦ ?_, ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩, fun x y z ↦ ?_⟩
  · rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, ← e.apply_symm_apply z,
      ← e.map_mul, ← e.map_mul, h.mul_assoc, e.map_mul, e.map_mul]
  · rw [← e.apply_symm_apply x, h.nondegenerate.1 (e.symm x) fun a ↦ by
      rw [e.map_form, e.apply_symm_apply]; exact hx (e a), e.map_zero]
  · rw [← e.apply_symm_apply y, h.nondegenerate.2 (e.symm y) fun a ↦ by
      rw [e.map_form, e.apply_symm_apply]; exact hy (e a), e.map_zero]
  · rw [e.symm_map_form, e.symm_map_form, e.symm.map_mul, e.symm.map_mul, h.frobenius_mul]

/-- The Frobenius pair property is invariant under `FrobeniusPairEquiv`. -/
theorem isFrobeniusPair_congr (e : σ ≃ₚ[F] τ) : IsFrobeniusPair σ ↔ IsFrobeniusPair τ :=
  ⟨isFrobeniusPair_mp e, isFrobeniusPair_mp e.symm⟩
end FrobeniusPairEquiv
end FrobeniusPair

section NonUnitalCounterexample
/-- `A_3(1, 0, 0)` with the identity bilinear form `diag(1, 1)` is an associative Frobenius pair
over any field `F`. -/
theorem algA3_100_isFrobeniusPair (F : Type*) [Field F] :
    IsFrobeniusPair (bilinOfMatrix (algA3_100 F) (1 : Matrix (Fin 2) (Fin 2) F)) := by
  rw [isFrobeniusPair_iff, bilinOfMatrix_nondegenerate_iff]
  refine ⟨fun x y z ↦ ?_, by simp, fun x y z ↦ ?_⟩
  · ext <;> simp only [mul_fst, mul_snd, algA3_100_entries] <;> ring
  · simp only [bilinOfMatrix_apply, mul_fst, mul_snd, algA3_100_entries, Matrix.one_apply_eq,
      Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true]; ring

/-- Remark on unitality for the annihilator characterization: `A_3(1, 0, 0)` is associative and
carries a nondegenerate associative bilinear form `diag(1, 1)` over any field `F`, yet is
non-unital and fails the double-annihilator and dimension identities on two-sided ideals
(`r(⊥) = ⊤`, `l(⊤) = F · e₂ ≠ ⊥`, and `finrank F (r(F · e₂)) + finrank F (F · e₂) = 3 ≠ 2`). -/
theorem algA3_100_nonunital_fails_annihilator_duality (F : Type*) [Field F] :
    (¬ ∃ one : (algA3_100 F).Alg, ∀ x, one * x = x ∧ x * one = x) ∧
    ({x : (algA3_100 F).Alg | ∀ y : (algA3_100 F).Alg, x * y = 0} =
      ((algA3_100 F).spanE2 : Set _)) ∧
    Module.finrank F (⊤ : Submodule F (algA3_100 F).Alg) +
        Module.finrank F (algA3_100 F).spanE2 ≠ Module.finrank F (algA3_100 F).Alg := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨one, hone⟩
    have h0 := congrArg Alg.snd (hone (algA3_100 F).e₂).1
    simp [mul_snd, algA3_100_entries] at h0
  · ext x; simp only [Set.mem_ofPred_eq, SetLike.mem_coe, mem_spanE2_iff]
    refine ⟨fun hx ↦ ?_, fun hx y ↦ ?_⟩
    · simpa [mul_fst, algA3_100_entries] using congrArg Alg.fst (hx (algA3_100 F).e₁)
    · ext <;> simp [mul_fst, mul_snd, hx, algA3_100_entries]
  · rw [finrank_top, (algA3_100 F).finrank_alg, (algA3_100 F).finrank_spanE2]; omega
end NonUnitalCounterexample

end Papers.arxiv_2308_05246
