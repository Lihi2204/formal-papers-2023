module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guram Samsonadze, Dali Zangurashvili,
   "Descent in the dual category of ternary rings", arXiv:2308.04747 (v1),
   https://arxiv.org/abs/2308.04747. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Flat.PureInjective
public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.Algebra.Module.PID
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Pure Ring Extensions, Mesablishvili Character Duality, Ideal Extension, and Amalgamation Failure

This module develops the commutative-algebraic theory of pure ring monomorphisms, character-module
duality for descent of modules, the ring-theoretic ideal extension property, and the failure of
amalgamation in commutative and associative unital rings, formalized under standard Lean axioms.

1. **Cohn's universal tensor-injectivity and character-splitting criteria for pure monomorphisms**:
   Over a commutative ring `R`, an `R`-linear map `u : K →ₗ[R] M` satisfies `LinearMap.IsPureMono`
   if and only if `u.rTensor N` (equivalently `u.lTensor N`) is injective for every `R`-module `N`,
   if and only if `u.rTensor N` is injective for every finitely presented (or finitely generated)
   `R`-module `N`, if and only if its Pontryagin–Lambek character dual
   `CharacterModule.dual u : CharacterModule M →ₗ[R] CharacterModule K` admits an `R`-linear
   section.
2. **Grothendieck's faithfully flat purity and Mesablishvili's duality theory for Joyal–Tierney
   codescent**:
   Every faithfully flat `R`-algebra satisfies `(Algebra.linearMap R S).IsPureMono`; pushout
   monomorphism stability along trivial square-zero extensions `TrivSqZeroExt R M` forces
   `(Algebra.linearMap R S).IsPureMono`; and conversely, purity of `Algebra.linearMap R S` implies
   conservativity of `- ⊗[R] S` together with purity of `LinearMap.ker d ↪ B₁` and `LinearMap.range
   d ↪ B₂` (hence preservation of equalizers) whenever `d.rTensor S` admits a contractible kernel.
3. **The ring-theoretic ideal extension property, PID and projective converses, and finite
   counterexample**:
   Pure `R`-algebra extensions satisfy `HasRingIdealExtension` (every ideal of `R` is contracted
   from `S`); conversely, `HasRingIdealExtension` implies `(Algebra.linearMap R S).IsPureMono`
   whenever `R` is a principal ideal domain or `S` is flat (in particular projective) over `R`, in
   which case `S` is faithfully flat over `R`. In general, the diagonal embedding of the `8`-element
   local ring `TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2)` into the product of its three `4`-element
   quotients satisfies `HasRingIdealExtension` while failing to be a pure monomorphism.
4. **Failure of amalgamation in commutative and associative unital rings**:
   The span of injective commutative ring homomorphisms `ℤ →+* TrivSqZeroExt ℤ AmalgamationMod` and
   `ℤ →+* ℚ` admits no injective amalgamation into any associative unital ring.

## Main declarations

- `Papers.«arxiv-2308.04747».isPureMono_iff_forall_rTensor_injective`,
  `Papers.«arxiv-2308.04747».isPureMono_iff_forall_lTensor_injective`,
  `Papers.«arxiv-2308.04747».isPureMono_iff_forall_rTensor_injective_of_finitePresentation`,
  `Papers.«arxiv-2308.04747».isPureMono_iff_forall_rTensor_injective_of_finite`,
  `Papers.«arxiv-2308.04747».isPureMono_iff_exists_dual_section`: Cohn's tensor-injectivity and
  character-dual splitting characterizations of `LinearMap.IsPureMono`.
- `Papers.«arxiv-2308.04747».isPureMono_algebraLinearMap_iff`,
  `Papers.«arxiv-2308.04747».isPureMono_of_forall_includeLeft_injective`,
  `Papers.«arxiv-2308.04747».isPureMono_of_faithfullyFlat`,
  `Papers.«arxiv-2308.04747».isPureMono_of_ringHom_faithfullyFlat`,
  `Papers.«arxiv-2308.04747».bijective_of_rTensor_bijective`,
  `Papers.«arxiv-2308.04747».isPureMono_ker_subtype_of_split_rTensor`,
  `Papers.«arxiv-2308.04747».isPureMono_range_subtype_of_split_rTensor`,
  `Papers.«arxiv-2308.04747».exact_rTensor_of_split_rTensor`: pushout-monomorphism necessity via
  `TrivSqZeroExt`, Grothendieck faithfully flat purity, conservativity, and Mesablishvili's
  split-equalizer preservation under pure extensions.
- `Papers.«arxiv-2308.04747».HasRingIdealExtension`,
  `Papers.«arxiv-2308.04747».hasRingIdealExtension_iff_comap_map`,
  `Papers.«arxiv-2308.04747».HasRingIdealExtension.injective`,
  `Papers.«arxiv-2308.04747».hasRingIdealExtension_of_isPureMono`,
  `Papers.«arxiv-2308.04747».isPureMono_of_hasRingIdealExtension_of_pid`,
  `Papers.«arxiv-2308.04747».faithfullyFlat_of_flat_of_hasRingIdealExtension`,
  `Papers.«arxiv-2308.04747».isPureMono_of_hasRingIdealExtension_of_flat`,
  `Papers.«arxiv-2308.04747».isPureMono_of_hasRingIdealExtension_of_projective`: the ring-theoretic
  ideal extension property, necessity for pure ring extensions, and PID / flat / projective
  converses.
- `Papers.«arxiv-2308.04747».CounterexampleR`, `Papers.«arxiv-2308.04747».CounterexampleS`,
  `Papers.«arxiv-2308.04747».counterexampleHom`,
  `Papers.«arxiv-2308.04747».counterexampleHom_injective`,
  `Papers.«arxiv-2308.04747».hasRingIdealExtension_counterexampleHom`,
  `Papers.«arxiv-2308.04747».not_isPureMono_counterexample`,
  `Papers.«arxiv-2308.04747».exists_hasRingIdealExtension_not_isPureMono`: explicit finite
  commutative ring extension (`8` elements into `64` elements) satisfying `HasRingIdealExtension`
  while failing `LinearMap.IsPureMono`.
- `Papers.«arxiv-2308.04747».AmalgamationMod`, `Papers.«arxiv-2308.04747».AmalgamationSpanA₁`,
  `Papers.«arxiv-2308.04747».amalgamationInl₁`, `Papers.«arxiv-2308.04747».amalgamationInl₂`,
  `Papers.«arxiv-2308.04747».not_injective_of_commutes_amalgamationSpan`,
  `Papers.«arxiv-2308.04747».exists_commRing_amalgamation_failure`: failure of the amalgamation
  property in commutative and associative unital rings.

## Source correspondence

- `main.tex`, lines 107–108: Grothendieck's faithfully flat
  codescent theorem (`isPureMono_of_faithfullyFlat`, `isPureMono_of_ringHom_faithfullyFlat`) and the
  Joyal–Tierney / Mesablishvili characterization components
  (`isPureMono_of_forall_includeLeft_injective`, `bijective_of_rTensor_bijective`,
  `exact_rTensor_of_split_rTensor`).
- `main.tex`, lines 110 and 275–276: failure of the amalgamation
  property in commutative rings (`not_injective_of_commutes_amalgamationSpan`,
  `exists_commRing_amalgamation_failure`).
- `main.tex`, lines 292–300 (including Proposition 4.3): Cohn's
  criterion for pure module monomorphisms (`isPureMono_iff_forall_rTensor_injective`), implication
  from module purity to the ring-theoretic ideal extension property
  (`hasRingIdealExtension_of_isPureMono`), counterexample to the general converse
  (`hasRingIdealExtension_counterexampleHom`, `not_isPureMono_counterexample`,
  `exists_hasRingIdealExtension_not_isPureMono`), and positive converses when `R` is a principal
  ideal domain (`isPureMono_of_hasRingIdealExtension_of_pid`) or `S` is projective as an `R`-module
  (`isPureMono_of_hasRingIdealExtension_of_projective`).
-/

@[expose] public section

namespace Papers.arxiv_2308_04747

open TensorProduct
open scoped DirectSum

/-! ### 1. Cohn's universal tensor-injectivity and character-splitting criteria -/

section CohnCriterion

universe u

variable {R : Type u} [CommRing R]
variable {K M : Type u} [AddCommGroup K] [Module R K] [AddCommGroup M] [Module R M]

private theorem pi_eq_sum_single_one {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Type*}
    [Semiring A] (v : ι → A) : v = ∑ i : ι, v i • Pi.single i (1 : A) := by
  funext j
  simp [Pi.single_apply]

private theorem dual_apply_val {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] (f : A →ₗ[R] B) (L : CharacterModule B) (a : A) :
    CharacterModule.dual f L a = L (f a) :=
  rfl

private theorem uncurry_tmul {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] (L : A →ₗ[R] CharacterModule B) (a : A) (b : B) :
    CharacterModule.uncurry L (a ⊗ₜ[R] b) = L a b := by
  have h := (CharacterModule.homEquiv (R := R) (A := A) (B := B)).symm_apply_apply L
  exact DFunLike.congr_fun (LinearMap.congr_fun h a) b

private theorem homEquiv_tmul {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] (L : A →ₗ[R] CharacterModule B) (a : A) (b : B) :
    CharacterModule.homEquiv L (a ⊗ₜ[R] b) = L a b :=
  uncurry_tmul L a b

/-- Forward direction of Cohn's criterion: every pure `R`-linear monomorphism `u : K →ₗ[R] M`
remains injective after right-tensoring with an arbitrary `R`-module `N`. -/
private theorem rTensor_injective_of_isPureMono {u : K →ₗ[R] M} (hu : u.IsPureMono)
    (N : Type u) [AddCommGroup N] [Module R N] : Function.Injective (u.rTensor N) := by
  classical
  refine (injective_iff_map_eq_zero (u.rTensor N)).mpr fun z hz ↦ ?_
  obtain ⟨s₀, rfl⟩ := TensorProduct.exists_finset z
  let l : ℕ := s₀.card
  let es : Fin l ≃ s₀ := s₀.equivFin.symm
  let k : Fin l → K := fun i ↦ (es i).1.1
  let n : Fin l → N := fun i ↦ (es i).1.2
  have hz_sum : ∑ x ∈ s₀, x.1 ⊗ₜ[R] x.2 = ∑ i : Fin l, k i ⊗ₜ[R] n i := by
    rw [← Finset.sum_coe_sort s₀, ← es.sum_comp]
  rw [hz_sum] at hz ⊢
  have hmn : ∑ i : Fin l, n i ⊗ₜ[R] u (k i) = (0 : N ⊗[R] M) := by
    have hc := congrArg (TensorProduct.comm R M N) hz
    simpa only [map_sum, LinearMap.rTensor_tmul, TensorProduct.comm_tmul, map_zero] using hc
  let G : (N →₀ R) →ₗ[R] N := Finsupp.linearCombination R id
  have hG_surj : Function.Surjective G := fun x ↦ ⟨Finsupp.single x 1, by simp [G]⟩
  have hexact : Function.Exact ((LinearMap.ker G).subtype.rTensor M) (G.rTensor M) :=
    rTensor_exact M G.exact_subtype_ker_map hG_surj
  let en : (N →₀ R) ⊗[R] M := ∑ i : Fin l, Finsupp.single (n i) 1 ⊗ₜ[R] u (k i)
  have hen_ker : en ∈ LinearMap.ker (G.rTensor M) := by simp [en, G, hmn]
  obtain ⟨kn, hkn⟩ : en ∈ LinearMap.range ((LinearMap.ker G).subtype.rTensor M) :=
    hexact.linearMap_ker_eq ▸ hen_ker
  obtain ⟨t₀, rfl⟩ := TensorProduct.exists_finset kn
  let m : ℕ := t₀.card
  let et : Fin m ≃ t₀ := t₀.equivFin.symm
  let w : Fin m → LinearMap.ker G := fun j ↦ (et j).1.1
  let y : Fin m → M := fun j ↦ (et j).1.2
  have hkn_sum :
      ∑ j : Fin m, ((w j : N →₀ R) ⊗ₜ[R] y j) =
        ∑ i : Fin l, Finsupp.single (n i) 1 ⊗ₜ[R] u (k i) := by
    have ht : ∑ x ∈ t₀, x.1 ⊗ₜ[R] x.2 = ∑ j : Fin m, w j ⊗ₜ[R] y j := by
      rw [← Finset.sum_coe_sort t₀, ← et.sum_comp]
    rw [ht] at hkn
    simpa only [map_sum, LinearMap.rTensor_tmul, Submodule.coe_subtype, en] using hkn
  let S : Finset N :=
    Finset.univ.image n ∪ Finset.univ.biUnion fun j : Fin m ↦ (w j : N →₀ R).support
  let a : Fin m → S → R := fun j x ↦ (w j : N →₀ R) x.1
  let b : S → K := fun x ↦ ∑ i : Fin l, (Finsupp.single (n i) (1 : R) x.1) • k i
  have ha_rel : ∀ j : Fin m, ∑ x : S, a j x • (x : N) = 0 := fun j ↦ by
    rw [Finset.sum_coe_sort S (fun x ↦ (w j : N →₀ R) x • x)]
    have hsupp : (w j : N →₀ R).support ⊆ S := fun x hx ↦
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hx⟩)
    rw [← Finsupp.sum_of_support_subset (w j : N →₀ R) hsupp (fun x r ↦ r • x)
      (fun x _ ↦ zero_smul R x)]
    exact LinearMap.mem_ker.mp (w j).2
  have hub : ∀ x : S, ∑ j : Fin m, a j x • y j = u (b x) := fun x ↦ by
    let evalX : (N →₀ R) ⊗[R] M →ₗ[R] M :=
      (TensorProduct.lid R M).toLinearMap.comp ((Finsupp.lapply x.1).rTensor M)
    have hev := congrArg evalX hkn_sum
    simpa only [evalX, map_sum, LinearMap.comp_apply, LinearMap.rTensor_tmul,
      Finsupp.lapply_apply, LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, b, map_smul,
      a] using hev
  let f : (S → R) →ₗ[R] (Fin m → R) :=
    { toFun := fun φ j ↦ ∑ x : S, φ x * a j x
      map_add' := fun φ₁ φ₂ ↦ by funext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r φ ↦ by funext j; simp [mul_assoc, Finset.mul_sum] }
  let g : (S → R) →ₗ[R] K :=
    { toFun := fun φ ↦ ∑ x : S, φ x • b x
      map_add' := fun φ₁ φ₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r φ ↦ by simp [mul_smul, Finset.smul_sum] }
  let h : (Fin m → R) →ₗ[R] M :=
    { toFun := fun ψ ↦ ∑ j : Fin m, ψ j • y j
      map_add' := fun ψ₁ ψ₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r ψ ↦ by simp [mul_smul, Finset.smul_sum] }
  have hfg : h.comp f = u.comp g := by
    refine LinearMap.ext fun φ ↦ ?_
    change ∑ j : Fin m, (∑ x : S, φ x * a j x) • y j = u (∑ x : S, φ x • b x)
    rw [map_sum]
    simp_rw [Finset.sum_smul, mul_smul, map_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.smul_sum, hub x]
  obtain ⟨h₀, hh₀⟩ := hu.2 f g ⟨h, hfg⟩
  let y₀ : Fin m → K := fun j ↦ h₀ (Pi.single j 1)
  have hh₀_apply : ∀ ψ : Fin m → R, h₀ ψ = ∑ j : Fin m, ψ j • y₀ j := fun ψ ↦ by
    conv_lhs => rw [pi_eq_sum_single_one ψ]
    simp [y₀, map_sum, map_smul]
  have hb_eq : ∀ x : S, b x = ∑ j : Fin m, a j x • y₀ j := fun x ↦ by
    have hx := LinearMap.congr_fun hh₀ (Pi.single x 1)
    rw [LinearMap.comp_apply, hh₀_apply] at hx
    have hfx : ∀ j : Fin m, f (Pi.single x 1) j = a j x := fun j ↦ by simp [f, Pi.single_apply]
    have hgx : g (Pi.single x 1) = b x := by simp [g, Pi.single_apply]
    simpa only [hfx, hgx] using hx.symm
  have hz_eq_b : ∑ i : Fin l, k i ⊗ₜ[R] n i = ∑ x : S, b x ⊗ₜ[R] (x : N) := by
    simp only [b, sum_tmul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [smul_tmul]
    rw [← tmul_sum, Finset.sum_coe_sort S (fun x ↦ (Finsupp.single (n i) (1 : R) x) • x)]
    have hsupp_i : (Finsupp.single (n i) (1 : R)).support ⊆ S := fun x hx ↦ by
      have hxn : x = n i := Finset.mem_singleton.mp (Finsupp.support_single_subset hx)
      exact hxn ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem n (Finset.mem_univ i))
    rw [← Finsupp.sum_of_support_subset (Finsupp.single (n i) (1 : R)) hsupp_i (fun x r ↦ r • x)
      (fun x _ ↦ zero_smul R x), Finsupp.sum_single_index (zero_smul R (n i)), one_smul]
  rw [hz_eq_b]
  simp_rw [hb_eq, sum_tmul, smul_tmul]
  rw [Finset.sum_comm]
  simp_rw [← tmul_sum, ha_rel, tmul_zero, Finset.sum_const_zero]

/-- Backward direction of Cohn's criterion: if `u.rTensor N` is injective for every finitely
presented `R`-module `N`, then `u : K →ₗ[R] M` is a pure monomorphism. -/
private theorem isPureMono_of_forall_rTensor_injective_of_finitePresentation {u : K →ₗ[R] M}
    (h_inj : ∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.FinitePresentation R N],
      Function.Injective (u.rTensor N)) : u.IsPureMono := by
  have hu_inj : Function.Injective u := by
    refine (injective_iff_map_eq_zero u).mpr fun x hx ↦ ?_
    have h0 : (u.rTensor R) (x ⊗ₜ[R] (1 : R)) = 0 := by simp [hx]
    have hx1 : x ⊗ₜ[R] (1 : R) = 0 := h_inj R (by simpa using h0)
    simpa using congrArg (TensorProduct.rid R K) hx1
  refine ⟨hu_inj, fun {P Q} _ _ _ _ _ _ f g ⟨h, hfg⟩ ↦ ?_⟩
  obtain ⟨s, _, π_P, _, hπ_P, _⟩ := Module.FinitePresentation.exists_fin' R P
  obtain ⟨n, m, π_Q, α, hπ_Q, hα⟩ := Module.FinitePresentation.exists_fin' R Q
  obtain ⟨f_lift, hf_lift⟩ := Module.projective_lifting_property π_Q (f.comp π_P) hπ_Q
  let b_rel : Fin m → Fin n → R := fun j ↦ α (Pi.single j 1)
  let b_eq : Fin s → Fin n → R := fun r ↦ f_lift (Pi.single r 1)
  let k_target : Fin s → K := fun r ↦ g (π_P (Pi.single r 1))
  let y_wit : Fin n → M := fun i ↦ h (π_Q (Pi.single i 1))
  have hy_apply : ∀ v : Fin n → R, h (π_Q v) = ∑ i : Fin n, v i • y_wit i := fun v ↦ by
    conv_lhs => rw [pi_eq_sum_single_one v]
    simp [y_wit, map_sum, map_smul]
  have hy_rel : ∀ j : Fin m, ∑ i : Fin n, b_rel j i • y_wit i = 0 := fun j ↦ by
    rw [← hy_apply (b_rel j)]
    have h0 : π_Q (α (Pi.single j 1)) = 0 := hα.apply_apply_eq_zero (Pi.single j 1)
    simp [b_rel, h0]
  have hy_eq : ∀ r : Fin s, ∑ i : Fin n, b_eq r i • y_wit i = u (k_target r) := fun r ↦ by
    rw [← hy_apply (b_eq r)]
    have hfl := LinearMap.congr_fun hf_lift (Pi.single r 1)
    have hhfg := LinearMap.congr_fun hfg (π_P (Pi.single r 1))
    simp only [LinearMap.comp_apply] at hfl hhfg
    simp [b_eq, k_target, hfl, hhfg]
  let W : Type u := (Fin m → R) × (Fin s → R)
  have hW_fp : Module.FinitePresentation R W := Module.finitePresentation_of_projective R W
  let Ψ : (Fin n → R) →ₗ[R] W :=
    { toFun := fun v ↦ (fun j ↦ ∑ i : Fin n, v i * b_rel j i, fun r ↦ ∑ i : Fin n, v i * b_eq r i)
      map_add' := fun v₁ v₂ ↦ Prod.ext
        (funext fun j ↦ by
          change ∑ i : Fin n, (v₁ i + v₂ i) * b_rel j i =
            (∑ i : Fin n, v₁ i * b_rel j i) + ∑ i : Fin n, v₂ i * b_rel j i
          simp_rw [add_mul, Finset.sum_add_distrib])
        (funext fun r ↦ by
          change ∑ i : Fin n, (v₁ i + v₂ i) * b_eq r i =
            (∑ i : Fin n, v₁ i * b_eq r i) + ∑ i : Fin n, v₂ i * b_eq r i
          simp_rw [add_mul, Finset.sum_add_distrib])
      map_smul' := fun c v ↦ Prod.ext
        (funext fun j ↦ by
          change ∑ i : Fin n, (c * v i) * b_rel j i = c * ∑ i : Fin n, v i * b_rel j i
          simp_rw [mul_assoc, ← Finset.mul_sum])
        (funext fun r ↦ by
          change ∑ i : Fin n, (c * v i) * b_eq r i = c * ∑ i : Fin n, v i * b_eq r i
          simp_rw [mul_assoc, ← Finset.mul_sum]) }
  let L : Submodule R W := LinearMap.range Ψ
  have hL_fg : L.FG := by
    rw [show L = Submodule.map Ψ ⊤ from (Submodule.map_top Ψ).symm]
    exact (Module.Finite.fg_top (R := R)).map Ψ
  let C : Type u := W ⧸ L
  have hC_fp : Module.FinitePresentation R C :=
    Module.finitePresentation_of_surjective L.mkQ L.mkQ_surjective
      (by simpa [L.ker_mkQ] using hL_fg)
  let z_W : K ⊗[R] W := ∑ r : Fin s, k_target r ⊗ₜ[R] ((0, Pi.single r 1) : W)
  let z : K ⊗[R] C := L.mkQ.lTensor K z_W
  have hz_zero : (u.rTensor C) z = 0 := by
    have h1 :
        (u.rTensor C) z =
          ∑ i : Fin n, y_wit i ⊗ₜ[R] L.mkQ ((0, fun r ↦ b_eq r i) : W) := by
      simp only [z, z_W, map_sum, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, ← hy_eq,
        sum_tmul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [smul_tmul, ← tmul_sum, ← map_smul, ← map_sum]
      congr 2
      refine Prod.ext ?_ (funext fun r ↦ ?_)
      · exact (map_sum (LinearMap.fst R (Fin m → R) (Fin s → R)) _ _).trans (by simp)
      · change (LinearMap.snd R (Fin m → R) (Fin s → R)
            (∑ x : Fin s, b_eq x i • ((0, Pi.single x 1) : W))) r = b_eq r i
        rw [map_sum]
        simp [Finset.sum_apply, Pi.single_apply]
    have h2 :
        (0 : M ⊗[R] C) =
          ∑ i : Fin n, y_wit i ⊗ₜ[R] L.mkQ ((fun j ↦ b_rel j i, 0) : W) := by
      have h0 :
          (0 : M ⊗[R] C) =
            ∑ j : Fin m,
              (∑ i : Fin n, b_rel j i • y_wit i) ⊗ₜ[R] L.mkQ ((Pi.single j 1, 0) : W) := by
        simp [hy_rel]
      rw [h0]
      simp_rw [sum_tmul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [smul_tmul, ← tmul_sum, ← map_smul, ← map_sum]
      congr 2
      refine Prod.ext (funext fun j ↦ ?_) ?_
      · change (LinearMap.fst R (Fin m → R) (Fin s → R)
            (∑ x : Fin m, b_rel x i • ((Pi.single x 1, 0) : W))) j = b_rel j i
        rw [map_sum]
        simp [Finset.sum_apply, Pi.single_apply]
      · exact (map_sum (LinearMap.snd R (Fin m → R) (Fin s → R)) _ _).trans (by simp)
    calc
      (u.rTensor C) z = (0 : M ⊗[R] C) + (u.rTensor C) z := (zero_add _).symm
      _ = ∑ i : Fin n,
            (y_wit i ⊗ₜ[R] L.mkQ ((fun j ↦ b_rel j i, 0) : W) +
              y_wit i ⊗ₜ[R] L.mkQ ((0, fun r ↦ b_eq r i) : W)) := by
          rw [h2, h1, ← Finset.sum_add_distrib]
      _ = ∑ i : Fin n, y_wit i ⊗ₜ[R] L.mkQ (Ψ (Pi.single i 1)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← tmul_add, ← map_add]
          congr 2
          exact Prod.ext
            (funext fun j ↦ by change b_rel j i + 0 = _; simp [Ψ, Pi.single_apply])
            (funext fun r ↦ by change 0 + b_eq r i = _; simp [Ψ, Pi.single_apply])
      _ = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hmem : L.mkQ (Ψ (Pi.single i 1)) = 0 :=
            (Submodule.Quotient.mk_eq_zero L).mpr ⟨Pi.single i 1, rfl⟩
          rw [hmem, tmul_zero]
  have hz_eq_zero : z = 0 := h_inj C (by simpa using hz_zero)
  have hexact_C : Function.Exact Ψ L.mkQ := LinearMap.exact_iff.mpr L.ker_mkQ
  have hexact_K : Function.Exact (Ψ.lTensor K) (L.mkQ.lTensor K) :=
    lTensor_exact K hexact_C L.mkQ_surjective
  have hzW_ker : z_W ∈ LinearMap.ker (L.mkQ.lTensor K) := hz_eq_zero
  obtain ⟨t, ht⟩ : z_W ∈ LinearMap.range (Ψ.lTensor K) := hexact_K.linearMap_ker_eq ▸ hzW_ker
  let e_pi : K ⊗[R] (Fin n → R) ≃ₗ[R] (Fin n → K) := TensorProduct.piScalarRight R R K (Fin n)
  let x : Fin n → K := e_pi t
  have ht_sum : t = ∑ i : Fin n, x i ⊗ₜ[R] Pi.single i 1 := by
    have hsymm : e_pi.symm x = t := e_pi.symm_apply_apply t
    conv_lhs => rw [← hsymm, ← Finset.univ_sum_single x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact TensorProduct.piScalarRight_symm_single R R K (Fin n) (x i) i
  have hΨt :
      ∑ i : Fin n, x i ⊗ₜ[R] Ψ (Pi.single i 1) =
        ∑ r : Fin s, k_target r ⊗ₜ[R] ((0, Pi.single r 1) : W) := by
    rw [ht_sum, map_sum] at ht
    simpa only [LinearMap.lTensor_tmul, z_W] using ht
  have hΨ_single :
      ∀ i : Fin n, Ψ (Pi.single i 1) = (fun j ↦ b_rel j i, fun r ↦ b_eq r i) := fun i ↦
    Prod.ext
      (funext fun j ↦ by simp [Ψ, Pi.single_apply])
      (funext fun r ↦ by simp [Ψ, Pi.single_apply])
  have hx_rel : ∀ j : Fin m, ∑ i : Fin n, b_rel j i • x i = 0 := fun j ↦ by
    let p₁ : K ⊗[R] W →ₗ[R] K :=
      (TensorProduct.rid R K).toLinearMap.comp
        (((LinearMap.proj j).comp (LinearMap.fst R (Fin m → R) (Fin s → R))).lTensor K)
    have hp₁ := congrArg p₁ hΨt
    simpa only [p₁, map_sum, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.fst_apply,
      LinearMap.proj_apply, hΨ_single, LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul,
      Pi.zero_apply, zero_smul, Finset.sum_const_zero] using hp₁
  have hx_eq : ∀ r : Fin s, ∑ i : Fin n, b_eq r i • x i = k_target r := fun r ↦ by
    let p₂ : K ⊗[R] W →ₗ[R] K :=
      (TensorProduct.rid R K).toLinearMap.comp
        (((LinearMap.proj r).comp (LinearMap.snd R (Fin m → R) (Fin s → R))).lTensor K)
    have hp₂ := congrArg p₂ hΨt
    simpa only [p₂, map_sum, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.snd_apply,
      LinearMap.proj_apply, hΨ_single, LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul,
      Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte] using hp₂
  let X : (Fin n → R) →ₗ[R] K :=
    { toFun := fun v ↦ ∑ i : Fin n, v i • x i
      map_add' := fun v₁ v₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by simp [mul_smul, Finset.smul_sum] }
  have hker_le : LinearMap.ker π_Q ≤ LinearMap.ker X := by
    rw [hα.linearMap_ker_eq]
    rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker, pi_eq_sum_single_one w, map_sum, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, map_smul]
    change (w j) • X (b_rel j) = 0
    simp [X, hx_rel j]
  let h₀ : Q →ₗ[R] K :=
    ((LinearMap.ker π_Q).liftQ X hker_le).comp (π_Q.quotKerEquivOfSurjective hπ_Q).symm.toLinearMap
  have hh₀_πQ : ∀ v : Fin n → R, h₀ (π_Q v) = X v := fun v ↦ by
    have hq : (π_Q.quotKerEquivOfSurjective hπ_Q).symm (π_Q v) = Submodule.Quotient.mk v :=
      (π_Q.quotKerEquivOfSurjective hπ_Q).injective (by simp)
    simp [h₀, hq]
  refine ⟨h₀, LinearMap.ext fun p ↦ ?_⟩
  obtain ⟨u_p, rfl⟩ := hπ_P p
  rw [pi_eq_sum_single_one u_p, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_smul, map_smul, map_smul]
  congr 1
  have hfl := LinearMap.congr_fun hf_lift (Pi.single r 1)
  simp only [LinearMap.comp_apply] at hfl
  rw [LinearMap.comp_apply, ← hfl, hh₀_πQ]
  exact hx_eq r

/-- Cohn's universal right-tensor injectivity criterion: over a commutative ring `R`, an `R`-linear
map `u : K →ₗ[R] M` is a pure monomorphism if and only if `u.rTensor N` is injective for every
`R`-module `N`. -/
theorem isPureMono_iff_forall_rTensor_injective (u : K →ₗ[R] M) :
    u.IsPureMono ↔ ∀ (N : Type u) [AddCommGroup N] [Module R N], Function.Injective (u.rTensor N) :=
  ⟨fun hu N _ _ ↦ rTensor_injective_of_isPureMono hu N,
    fun h ↦ isPureMono_of_forall_rTensor_injective_of_finitePresentation fun N _ _ _ ↦ h N⟩

/-- Cohn's universal left-tensor injectivity criterion: over a commutative ring `R`, an `R`-linear
map `u : K →ₗ[R] M` is a pure monomorphism if and only if `u.lTensor N` is injective for every
`R`-module `N`. -/
theorem isPureMono_iff_forall_lTensor_injective (u : K →ₗ[R] M) :
    u.IsPureMono ↔
      ∀ (N : Type u) [AddCommGroup N] [Module R N], Function.Injective (u.lTensor N) := by
  rw [isPureMono_iff_forall_rTensor_injective]
  refine ⟨fun h N _ _ x y hxy ↦ ?_, fun h N _ _ x y hxy ↦ ?_⟩
  · apply (TensorProduct.comm R N K).injective
    apply h N
    apply (TensorProduct.comm R M N).injective
    have hcomm :
        (TensorProduct.comm R M N).toLinearMap.comp
            ((u.rTensor N).comp (TensorProduct.comm R N K).toLinearMap) =
          u.lTensor N := by ext; rfl
    exact LinearMap.congr_fun hcomm x ▸ LinearMap.congr_fun hcomm y ▸ hxy
  · apply (TensorProduct.comm R K N).injective
    apply h N
    apply (TensorProduct.comm R N M).injective
    have hcomm :
        (TensorProduct.comm R N M).toLinearMap.comp
            ((u.lTensor N).comp (TensorProduct.comm R K N).toLinearMap) =
          u.rTensor N := by ext; rfl
    exact LinearMap.congr_fun hcomm x ▸ LinearMap.congr_fun hcomm y ▸ hxy

/-- Finitely presented reduction of Cohn's criterion: over a commutative ring `R`, `u : K →ₗ[R] M`
is a pure monomorphism if and only if `u.rTensor N` is injective for every finitely presented
`R`-module `N`. -/
theorem isPureMono_iff_forall_rTensor_injective_of_finitePresentation (u : K →ₗ[R] M) :
    u.IsPureMono ↔
      ∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.FinitePresentation R N],
        Function.Injective (u.rTensor N) :=
  ⟨fun hu N _ _ _ ↦ rTensor_injective_of_isPureMono hu N,
    isPureMono_of_forall_rTensor_injective_of_finitePresentation⟩

/-- Finitely generated reduction of Cohn's criterion: over a commutative ring `R`, `u : K →ₗ[R] M`
is a pure monomorphism if and only if `u.rTensor N` is injective for every finitely generated
`R`-module `N`. -/
theorem isPureMono_iff_forall_rTensor_injective_of_finite (u : K →ₗ[R] M) :
    u.IsPureMono ↔
      ∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N],
        Function.Injective (u.rTensor N) :=
  ⟨fun hu N _ _ _ ↦ rTensor_injective_of_isPureMono hu N,
    fun h ↦ isPureMono_of_forall_rTensor_injective_of_finitePresentation fun N _ _ _ ↦ h N⟩

/-- Pontryagin–Lambek character-dual splitting criterion for purity: over a commutative ring `R`, an
`R`-linear map `u : K →ₗ[R] M` is a pure monomorphism if and only if its character-module dual
`CharacterModule.dual u : CharacterModule M →ₗ[R] CharacterModule K` admits an `R`-linear section
`s : CharacterModule K →ₗ[R] CharacterModule M`. -/
theorem isPureMono_iff_exists_dual_section (u : K →ₗ[R] M) :
    u.IsPureMono ↔
      ∃ s : CharacterModule K →ₗ[R] CharacterModule M,
        (CharacterModule.dual u).comp s = LinearMap.id := by
  constructor
  · intro hu
    have hinj : Function.Injective (u.lTensor (CharacterModule K)) :=
      (isPureMono_iff_forall_lTensor_injective u).mp hu (CharacterModule K)
    obtain ⟨C, hC⟩ := CharacterModule.dual_surjective_of_injective (u.lTensor (CharacterModule K))
      hinj (CharacterModule.homEquiv (LinearMap.id : CharacterModule K →ₗ[R] CharacterModule K))
    refine ⟨CharacterModule.curry C, ?_⟩
    ext χ x
    have hCx := DFunLike.congr_fun hC (χ ⊗ₜ[R] x)
    rw [dual_apply_val, LinearMap.lTensor_tmul, homEquiv_tmul, LinearMap.id_apply] at hCx
    change C (χ ⊗ₜ[R] u x) = χ x
    exact hCx
  · rintro ⟨s, hs⟩
    rw [isPureMono_iff_forall_lTensor_injective]
    intro N _ _
    refine (injective_iff_map_eq_zero (u.lTensor N)).mpr fun z hz ↦ ?_
    refine CharacterModule.eq_zero_of_character_apply fun c ↦ ?_
    let c' : CharacterModule (N ⊗[R] M) :=
      CharacterModule.uncurry (s.comp (CharacterModule.curry c))
    have hc_eq : CharacterModule.dual (u.lTensor N) c' = c := by
      ext w
      induction w using TensorProduct.inductionOn with
      | tmul n x =>
        have hs1 := LinearMap.congr_fun hs (CharacterModule.curry c n)
        rw [LinearMap.comp_apply, LinearMap.id_apply] at hs1
        have hsx := DFunLike.congr_fun hs1 x
        rw [dual_apply_val, CharacterModule.curry_apply_apply] at hsx
        rw [dual_apply_val, LinearMap.lTensor_tmul]
        dsimp only [c']
        rw [uncurry_tmul, LinearMap.comp_apply]
        exact hsx
      | add a b ha hb => rw [map_add, map_add, ha, hb]
    rw [← hc_eq, dual_apply_val, hz, map_zero]

end CohnCriterion

/-! ### 2. Mesablishvili character duality, faithfully flat purity, and Joyal–Tierney components -/

section MesablishviliDuality

universe u

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

/-- Canonical `R`-linear unit map `M →ₗ[R] M ⊗[R] S` sending `m ↦ m ⊗ₜ[R] 1`. -/
private noncomputable def tensorUnit (M : Type u) [AddCommGroup M] [Module R M] :
    M →ₗ[R] M ⊗[R] S :=
  (TensorProduct.mk R M S).flip (1 : S)

@[simp]
private theorem tensorUnit_apply {M : Type u} [AddCommGroup M] [Module R M] (m : M) :
    tensorUnit (R := R) (S := S) M m = m ⊗ₜ[R] (1 : S) :=
  rfl

private theorem lTensor_algebraLinearMap_eq {M : Type u} [AddCommGroup M] [Module R M]
    (z : M ⊗[R] R) :
    (Algebra.linearMap R S).lTensor M z = (TensorProduct.rid R M z) ⊗ₜ[R] (1 : S) := by
  induction z using TensorProduct.inductionOn with
  | tmul m r =>
    simp [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, tmul_smul, smul_tmul]
  | add x y hx hy => rw [map_add, map_add, add_tmul, hx, hy]

/-- For a commutative `R`-algebra `S`, `Algebra.linearMap R S : R →ₗ[R] S` is a pure monomorphism of
`R`-modules if and only if the unit map `m ↦ m ⊗ₜ[R] (1 : S)` is injective for every `R`-module
`M`. -/
theorem isPureMono_algebraLinearMap_iff :
    (Algebra.linearMap R S).IsPureMono ↔
      ∀ (M : Type u) [AddCommGroup M] [Module R M],
        Function.Injective (fun m : M ↦ m ⊗ₜ[R] (1 : S)) := by
  rw [isPureMono_iff_forall_lTensor_injective]
  refine ⟨fun h M _ _ x y hxy ↦ ?_, fun h M _ _ z₁ z₂ hz ↦ ?_⟩
  · have hl :
        (Algebra.linearMap R S).lTensor M (x ⊗ₜ[R] (1 : R)) =
          (Algebra.linearMap R S).lTensor M (y ⊗ₜ[R] (1 : R)) := by simpa using hxy
    simpa using congrArg (TensorProduct.rid R M) (h M hl)
  · apply (TensorProduct.rid R M).injective
    apply h M
    change (TensorProduct.rid R M z₁) ⊗ₜ[R] (1 : S) = (TensorProduct.rid R M z₂) ⊗ₜ[R] (1 : S)
    rw [← lTensor_algebraLinearMap_eq (S := S) z₁, ← lTensor_algebraLinearMap_eq (S := S) z₂, hz]

/-- Necessity of module purity from universal pushout injectivity along `R → S` in commutative
rings: if `Algebra.TensorProduct.includeLeft : T →ₐ[R] T ⊗[R] S` is injective for every commutative
`R`-algebra `T`, then `Algebra.linearMap R S` is a pure `R`-module monomorphism (proved by testing
on trivial square-zero extensions `TrivSqZeroExt R M`). -/
theorem isPureMono_of_forall_includeLeft_injective
    (h : ∀ (T : Type u) [CommRing T] [Algebra R T],
      Function.Injective (Algebra.TensorProduct.includeLeft : T →ₐ[R] T ⊗[R] S)) :
    (Algebra.linearMap R S).IsPureMono := by
  rw [isPureMono_algebraLinearMap_iff]
  intro M _ _
  let _ : Module Rᵐᵒᵖ M := Module.compHom M (RingEquiv.toOpposite R).symm.toRingHom
  let _ : IsCentralScalar R M := ⟨fun _ _ ↦ rfl⟩
  let T : Type u := TrivSqZeroExt R M
  intro m₁ m₂ hm
  have hinc :
      (Algebra.TensorProduct.includeLeft : T →ₐ[R] T ⊗[R] S) (TrivSqZeroExt.inr m₁) =
        (Algebra.TensorProduct.includeLeft : T →ₐ[R] T ⊗[R] S) (TrivSqZeroExt.inr m₂) :=
    congrArg ((TrivSqZeroExt.inrHom R M).rTensor S) hm
  exact TrivSqZeroExt.inr_injective (h T hinc)

/-- Grothendieck's faithfully flat purity theorem: if `S` is a faithfully flat commutative
`R`-algebra, then `Algebra.linearMap R S : R →ₗ[R] S` is a pure monomorphism of `R`-modules. -/
theorem isPureMono_of_faithfullyFlat [Module.FaithfullyFlat R S] :
    (Algebra.linearMap R S).IsPureMono := by
  rw [isPureMono_algebraLinearMap_iff]
  intro M _ _ m₁ m₂ hm
  have hsub : (m₁ - m₂) ⊗ₜ[R] (1 : S) = 0 := by rw [sub_tmul, sub_eq_zero.mpr hm]
  have hcomm : (1 : S) ⊗ₜ[R] (m₁ - m₂) = 0 := by
    simpa using congrArg (TensorProduct.comm R M S) hsub
  exact sub_eq_zero.mp
    ((Module.FaithfullyFlat.one_tmul_eq_zero_iff R M (A := S) (m₁ - m₂)).mp hcomm)

/-- Ring-homomorphism form of Grothendieck's faithfully flat purity theorem: for a faithfully flat
homomorphism `f : R →+* S` of commutative rings, `f` viewed as an `R`-linear map is a pure
monomorphism. -/
theorem isPureMono_of_ringHom_faithfullyFlat {R' S' : Type u} [CommRing R'] [CommRing S']
    {f : R' →+* S'} (hf : f.FaithfullyFlat) :
    (let _ : Algebra R' S' := f.toAlgebra; (Algebra.linearMap R' S').IsPureMono) := by
  let _ : Algebra R' S' := f.toAlgebra
  have _ : Module.FaithfullyFlat R' S' := hf
  exact isPureMono_of_faithfullyFlat

/-- Conservativity of base change along a pure `R`-algebra extension: if
`(Algebra.linearMap R S).IsPureMono` holds and `g.rTensor S : B₁ ⊗[R] S →ₗ[R] B₂ ⊗[R] S` is
bijective, then `g : B₁ →ₗ[R] B₂` is bijective. -/
theorem bijective_of_rTensor_bijective (hp : (Algebra.linearMap R S).IsPureMono)
    {B₁ B₂ : Type u} [AddCommGroup B₁] [Module R B₁] [AddCommGroup B₂] [Module R B₂]
    {g : B₁ →ₗ[R] B₂} (hg : Function.Bijective (g.rTensor S)) :
    Function.Bijective g := by
  have hp_unit := isPureMono_algebraLinearMap_iff.mp hp
  refine ⟨(injective_iff_map_eq_zero g).mpr fun x hx ↦ ?_, fun y ↦ ?_⟩
  · have hgx : (g.rTensor S) (x ⊗ₜ[R] (1 : S)) = 0 := by simp [hx]
    have hx1 : x ⊗ₜ[R] (1 : S) = 0 := hg.1 (by simpa using hgx)
    exact hp_unit B₁ (by simpa using hx1)
  · let C : Type u := B₂ ⧸ LinearMap.range g
    let π : B₂ →ₗ[R] C := (LinearMap.range g).mkQ
    have hexact : Function.Exact (g.rTensor S) (π.rTensor S) :=
      rTensor_exact S (LinearMap.exact_iff.mpr (LinearMap.range g).ker_mkQ)
        (LinearMap.range g).mkQ_surjective
    have hker : π y ⊗ₜ[R] (1 : S) = 0 := by
      obtain ⟨w, hw⟩ := hg.2 (y ⊗ₜ[R] (1 : S))
      change (π.rTensor S) (y ⊗ₜ[R] (1 : S)) = 0
      rw [← hw]
      exact hexact.apply_apply_eq_zero w
    have hπy : π y = 0 := hp_unit C (by simpa using hker)
    exact (Submodule.Quotient.mk_eq_zero (LinearMap.range g)).mp hπy

/-- Natural character-module section `CharacterModule M →ₗ[R] CharacterModule (M ⊗[R] S)` induced by
an `R`-linear section `σ` of `CharacterModule.dual (Algebra.linearMap R S)`. -/
private noncomputable def dualUnitSection
    (σ : CharacterModule R →ₗ[R] CharacterModule S)
    (M : Type u) [AddCommGroup M] [Module R M] :
    CharacterModule M →ₗ[R] CharacterModule (M ⊗[R] S) :=
  CharacterModule.uncurry.comp
    ((LinearMap.llcomp R M (CharacterModule R) (CharacterModule S) σ).comp
      ((CharacterModule.curry (R := R) (A := M) (B := R)).comp
        (CharacterModule.dual (TensorProduct.rid R M).toLinearMap)))

private theorem dual_tensorUnit_comp_dualUnitSection
    {σ : CharacterModule R →ₗ[R] CharacterModule S}
    (hσ : (CharacterModule.dual (Algebra.linearMap R S)).comp σ = LinearMap.id)
    (M : Type u) [AddCommGroup M] [Module R M] :
    (CharacterModule.dual (tensorUnit (R := R) (S := S) M)).comp (dualUnitSection σ M) =
      LinearMap.id := by
  ext χ m
  let L : CharacterModule R :=
    CharacterModule.curry (CharacterModule.dual (TensorProduct.rid R M).toLinearMap χ) m
  have hσ1 := LinearMap.congr_fun hσ L
  rw [LinearMap.comp_apply, LinearMap.id_apply] at hσ1
  have h1 := DFunLike.congr_fun hσ1 (1 : R)
  rw [dual_apply_val, Algebra.linearMap_apply, map_one] at h1
  have hL1 : L (1 : R) = χ m := by
    change χ ((TensorProduct.rid R M) (m ⊗ₜ[R] (1 : R))) = χ m
    rw [TensorProduct.rid_tmul, one_smul]
  rw [LinearMap.comp_apply, LinearMap.id_apply, dual_apply_val, tensorUnit_apply]
  dsimp only [dualUnitSection]
  rw [LinearMap.comp_apply, uncurry_tmul]
  exact h1.trans hL1

private theorem dual_rTensor_comp_dualUnitSection
    (σ : CharacterModule R →ₗ[R] CharacterModule S)
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) :
    (CharacterModule.dual (f.rTensor S)).comp (dualUnitSection σ N) =
      (dualUnitSection σ M).comp (CharacterModule.dual f) := by
  ext χ z
  induction z using TensorProduct.inductionOn with
  | tmul m s =>
    have harg :
        CharacterModule.curry (CharacterModule.dual (TensorProduct.rid R N).toLinearMap χ) (f m) =
          CharacterModule.curry
            (CharacterModule.dual (TensorProduct.rid R M).toLinearMap (CharacterModule.dual f χ))
            m := by
      ext r
      change χ ((TensorProduct.rid R N) (f m ⊗ₜ[R] r)) =
        χ (f ((TensorProduct.rid R M) (m ⊗ₜ[R] r)))
      rw [TensorProduct.rid_tmul, TensorProduct.rid_tmul, f.map_smul]
    simp only [dualUnitSection, LinearMap.comp_apply, dual_apply_val, LinearMap.rTensor_tmul,
      uncurry_tmul, LinearMap.llcomp_apply, harg]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Mesablishvili's kernel-purity lemma: if `(Algebra.linearMap R S).IsPureMono` holds and
`d.rTensor S : B₁ ⊗[R] S →ₗ[R] B₂ ⊗[R] S` admits a contractible kernel `(E_S, e, r, t)` as
`R`-linear maps, then `(LinearMap.ker d).subtype : LinearMap.ker d →ₗ[R] B₁` is a pure monomorphism
of `R`-modules. -/
theorem isPureMono_ker_subtype_of_split_rTensor (hp : (Algebra.linearMap R S).IsPureMono)
    {B₁ B₂ E_S : Type u} [AddCommGroup B₁] [Module R B₁] [AddCommGroup B₂] [Module R B₂]
    [AddCommGroup E_S] [Module R E_S] {d : B₁ →ₗ[R] B₂}
    {e : E_S →ₗ[R] B₁ ⊗[R] S} {r : B₁ ⊗[R] S →ₗ[R] E_S} {t : B₂ ⊗[R] S →ₗ[R] B₁ ⊗[R] S}
    (hde : (d.rTensor S).comp e = 0)
    (ht : t.comp (d.rTensor S) + e.comp r = LinearMap.id) :
    (LinearMap.ker d).subtype.IsPureMono := by
  obtain ⟨σ, hσ⟩ := (isPureMono_iff_exists_dual_section (Algebra.linearMap R S)).mp hp
  rw [isPureMono_iff_exists_dual_section]
  let K : Submodule R B₁ := LinearMap.ker d
  let ι_K : K →ₗ[R] B₁ := K.subtype
  let I : Submodule R B₂ := LinearMap.range d
  let ι_I : I →ₗ[R] B₂ := I.subtype
  let q : B₁ →ₗ[R] I := d.rangeRestrict
  let Q_K : CharacterModule B₁ →ₗ[R] CharacterModule B₁ :=
    (CharacterModule.dual (tensorUnit (R := R) (S := S) B₁)).comp
      ((CharacterModule.dual (e.comp r)).comp (dualUnitSection σ B₁))
  have hQ_comp : (CharacterModule.dual ι_K).comp Q_K = CharacterModule.dual ι_K := by
    ext χ k
    have hk : d (ι_K k) = 0 := k.2
    have her : (e.comp r) ((ι_K k) ⊗ₜ[R] (1 : S)) = (ι_K k) ⊗ₜ[R] (1 : S) := by
      have htk := LinearMap.congr_fun ht ((ι_K k) ⊗ₜ[R] (1 : S))
      simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul, hk, zero_tmul,
        map_zero, zero_add, LinearMap.id_apply] using htk
    have hunit :=
      DFunLike.congr_fun (LinearMap.congr_fun (dual_tensorUnit_comp_dualUnitSection hσ B₁) χ)
        (ι_K k)
    rw [LinearMap.comp_apply, dual_apply_val, tensorUnit_apply, LinearMap.id_apply] at hunit
    change (dualUnitSection σ B₁ χ) ((e.comp r) ((ι_K k) ⊗ₜ[R] (1 : S))) = χ (ι_K k)
    rw [her]
    exact hunit
  have hker_le : LinearMap.ker (CharacterModule.dual ι_K) ≤ LinearMap.ker Q_K := by
    intro χ hχ
    have hker_q : (LinearMap.ker q).toAddSubgroup ≤ AddMonoidHom.ker χ := fun x hx ↦ by
      have hxK : x ∈ K := by simpa [K, q] using hx
      exact DFunLike.congr_fun hχ ⟨x, hxK⟩
    let χ_I : CharacterModule I :=
      (QuotientAddGroup.lift (LinearMap.ker q).toAddSubgroup χ hker_q).comp
        (q.quotKerEquivOfSurjective d.surjective_rangeRestrict).symm.toAddMonoidHom
    have hχ_q : CharacterModule.dual q χ_I = χ := by
      ext x
      have hqx :
          (q.quotKerEquivOfSurjective d.surjective_rangeRestrict).symm (q x) =
            Submodule.Quotient.mk x :=
        (q.quotKerEquivOfSurjective d.surjective_rangeRestrict).injective (by simp)
      change (QuotientAddGroup.lift (LinearMap.ker q).toAddSubgroup χ hker_q)
          ((q.quotKerEquivOfSurjective d.surjective_rangeRestrict).symm (q x)) = χ x
      rw [hqx]
      rfl
    obtain ⟨ψ, hψ⟩ := CharacterModule.dual_surjective_of_injective ι_I I.injective_subtype χ_I
    have hχ_d : χ = CharacterModule.dual d ψ := by
      rw [← hχ_q, ← hψ]
      ext x
      rfl
    rw [LinearMap.mem_ker, hχ_d]
    ext b₁
    have hnat :=
      DFunLike.congr_fun (LinearMap.congr_fun (dual_rTensor_comp_dualUnitSection σ d) ψ)
        (e (r (b₁ ⊗ₜ[R] (1 : S))))
    rw [LinearMap.comp_apply, dual_apply_val, LinearMap.comp_apply] at hnat
    have hde0 : (d.rTensor S) (e (r (b₁ ⊗ₜ[R] (1 : S)))) = 0 :=
      LinearMap.congr_fun hde (r (b₁ ⊗ₜ[R] (1 : S)))
    change (dualUnitSection σ B₁ (CharacterModule.dual d ψ)) (e (r (b₁ ⊗ₜ[R] (1 : S)))) = 0
    rw [← hnat, hde0, map_zero]
  have hdual_surj : Function.Surjective (CharacterModule.dual ι_K) :=
    CharacterModule.dual_surjective_of_injective ι_K K.injective_subtype
  let s_K : CharacterModule K →ₗ[R] CharacterModule B₁ :=
    ((LinearMap.ker (CharacterModule.dual ι_K)).liftQ Q_K hker_le).comp
      ((CharacterModule.dual ι_K).quotKerEquivOfSurjective hdual_surj).symm.toLinearMap
  refine ⟨s_K, LinearMap.ext fun α ↦ ?_⟩
  obtain ⟨χ, rfl⟩ := hdual_surj α
  have hqχ :
      ((CharacterModule.dual ι_K).quotKerEquivOfSurjective hdual_surj).symm
          (CharacterModule.dual ι_K χ) =
        Submodule.Quotient.mk χ :=
    ((CharacterModule.dual ι_K).quotKerEquivOfSurjective hdual_surj).injective
      ((LinearMap.quotKerEquivOfSurjective _ hdual_surj).apply_symm_apply _)
  have hsK_eq : s_K (CharacterModule.dual ι_K χ) = Q_K χ := by
    dsimp only [s_K]
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hqχ, Submodule.liftQ_apply]
  change CharacterModule.dual ι_K (s_K (CharacterModule.dual ι_K χ)) = CharacterModule.dual ι_K χ
  rw [hsK_eq]
  exact LinearMap.congr_fun hQ_comp χ

/-- Mesablishvili's image-purity lemma: if `(Algebra.linearMap R S).IsPureMono` holds and
`d.rTensor S : B₁ ⊗[R] S →ₗ[R] B₂ ⊗[R] S` admits a contractible kernel `(E_S, e, r, t)` as
`R`-linear maps, then `(LinearMap.range d).subtype : LinearMap.range d →ₗ[R] B₂` is a pure
monomorphism of `R`-modules. -/
theorem isPureMono_range_subtype_of_split_rTensor (hp : (Algebra.linearMap R S).IsPureMono)
    {B₁ B₂ E_S : Type u} [AddCommGroup B₁] [Module R B₁] [AddCommGroup B₂] [Module R B₂]
    [AddCommGroup E_S] [Module R E_S] {d : B₁ →ₗ[R] B₂}
    {e : E_S →ₗ[R] B₁ ⊗[R] S} {r : B₁ ⊗[R] S →ₗ[R] E_S} {t : B₂ ⊗[R] S →ₗ[R] B₁ ⊗[R] S}
    (hde : (d.rTensor S).comp e = 0)
    (ht : t.comp (d.rTensor S) + e.comp r = LinearMap.id) :
    (LinearMap.range d).subtype.IsPureMono := by
  obtain ⟨σ, hσ⟩ := (isPureMono_iff_exists_dual_section (Algebra.linearMap R S)).mp hp
  rw [isPureMono_iff_exists_dual_section]
  let I : Submodule R B₂ := LinearMap.range d
  let ι_I : I →ₗ[R] B₂ := I.subtype
  let q : B₁ →ₗ[R] I := d.rangeRestrict
  let s_I : CharacterModule I →ₗ[R] CharacterModule B₂ :=
    (CharacterModule.dual (tensorUnit (R := R) (S := S) B₂)).comp
      ((CharacterModule.dual t).comp ((dualUnitSection σ B₁).comp (CharacterModule.dual q)))
  refine ⟨s_I, LinearMap.ext fun α ↦ ?_⟩
  obtain ⟨β, rfl⟩ := CharacterModule.dual_surjective_of_injective ι_I I.injective_subtype α
  ext y
  obtain ⟨x, rfl⟩ := d.surjective_rangeRestrict y
  have hnat := LinearMap.congr_fun (dual_rTensor_comp_dualUnitSection σ d) β
  simp only [LinearMap.comp_apply] at hnat
  have htd : t (d x ⊗ₜ[R] (1 : S)) = x ⊗ₜ[R] (1 : S) - e (r (x ⊗ₜ[R] (1 : S))) := by
    have htx := LinearMap.congr_fun ht (x ⊗ₜ[R] (1 : S))
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul,
      LinearMap.id_apply] at htx
    exact eq_sub_of_add_eq htx
  have he_zero :
      (dualUnitSection σ B₁ (CharacterModule.dual d β)) (e (r (x ⊗ₜ[R] (1 : S)))) = 0 := by
    rw [← hnat, dual_apply_val]
    have hde0 : (d.rTensor S) (e (r (x ⊗ₜ[R] (1 : S)))) = 0 :=
      LinearMap.congr_fun hde (r (x ⊗ₜ[R] (1 : S)))
    rw [hde0, map_zero]
  have hunit :=
    DFunLike.congr_fun
      (LinearMap.congr_fun (dual_tensorUnit_comp_dualUnitSection hσ B₁) (CharacterModule.dual d β))
      x
  rw [LinearMap.comp_apply, dual_apply_val, tensorUnit_apply, LinearMap.id_apply] at hunit
  have hsI_val :
      (s_I (CharacterModule.dual ι_I β)) (d x) =
        (dualUnitSection σ B₁ (CharacterModule.dual d β)) (t (d x ⊗ₜ[R] (1 : S))) := rfl
  change (s_I (CharacterModule.dual ι_I β)) (d x) = β (d x)
  rw [hsI_val, htd, map_sub, he_zero, sub_zero]
  exact hunit

/-- Mesablishvili's preservation of contractible equalizers along pure `R`-algebra extensions: if
`(Algebra.linearMap R S).IsPureMono` holds and `d.rTensor S : B₁ ⊗[R] S →ₗ[R] B₂ ⊗[R] S` admits a
contractible kernel `(E_S, e, r, t)`, then `(LinearMap.ker d).subtype.rTensor S` is injective,
exact with `d.rTensor S`, and induces a bijection `r ∘ ((LinearMap.ker d).subtype.rTensor S)` from
`(LinearMap.ker d) ⊗[R] S` onto `E_S`. -/
theorem exact_rTensor_of_split_rTensor (hp : (Algebra.linearMap R S).IsPureMono)
    {B₁ B₂ E_S : Type u} [AddCommGroup B₁] [Module R B₁] [AddCommGroup B₂] [Module R B₂]
    [AddCommGroup E_S] [Module R E_S] {d : B₁ →ₗ[R] B₂}
    {e : E_S →ₗ[R] B₁ ⊗[R] S} {r : B₁ ⊗[R] S →ₗ[R] E_S} {t : B₂ ⊗[R] S →ₗ[R] B₁ ⊗[R] S}
    (hre : r.comp e = LinearMap.id)
    (hde : (d.rTensor S).comp e = 0)
    (ht : t.comp (d.rTensor S) + e.comp r = LinearMap.id) :
    Function.Injective ((LinearMap.ker d).subtype.rTensor S) ∧
      Function.Exact ((LinearMap.ker d).subtype.rTensor S) (d.rTensor S) ∧
      Function.Bijective (r.comp ((LinearMap.ker d).subtype.rTensor S)) := by
  have hp_K : (LinearMap.ker d).subtype.IsPureMono :=
    isPureMono_ker_subtype_of_split_rTensor hp hde ht
  have hp_I : (LinearMap.range d).subtype.IsPureMono :=
    isPureMono_range_subtype_of_split_rTensor hp hde ht
  have hinj_K : Function.Injective ((LinearMap.ker d).subtype.rTensor S) :=
    (isPureMono_iff_forall_rTensor_injective (LinearMap.ker d).subtype).mp hp_K S
  have hinj_I : Function.Injective ((LinearMap.range d).subtype.rTensor S) :=
    (isPureMono_iff_forall_rTensor_injective (LinearMap.range d).subtype).mp hp_I S
  have hexact_q : Function.Exact (LinearMap.ker d).subtype d.rangeRestrict := by
    rw [LinearMap.exact_iff, Submodule.range_subtype]
    ext x
    simp
  have hexact_qS :
      Function.Exact ((LinearMap.ker d).subtype.rTensor S) (d.rangeRestrict.rTensor S) :=
    rTensor_exact S hexact_q d.surjective_rangeRestrict
  have hexact_d : Function.Exact ((LinearMap.ker d).subtype.rTensor S) (d.rTensor S) := by
    refine LinearMap.exact_iff.mpr ?_
    have hd_fac :
        d.rTensor S =
          ((LinearMap.range d).subtype.rTensor S).comp (d.rangeRestrict.rTensor S) := by
      rw [← LinearMap.rTensor_comp]
      rfl
    rw [hd_fac, ← hexact_qS.linearMap_ker_eq]
    ext z
    simp only [LinearMap.mem_ker, LinearMap.comp_apply]
    exact ⟨fun hz ↦ hinj_I (by simpa using hz), fun hz ↦ by simp [hz]⟩
  refine ⟨hinj_K, hexact_d, ?_⟩
  refine ⟨(injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_, fun y ↦ ?_⟩
  · apply hinj_K
    rw [map_zero]
    have hdz : (d.rTensor S) (((LinearMap.ker d).subtype.rTensor S) z) = 0 :=
      hexact_d.apply_apply_eq_zero z
    have htz := LinearMap.congr_fun ht (((LinearMap.ker d).subtype.rTensor S) z)
    rw [LinearMap.add_apply, LinearMap.comp_apply, hdz, map_zero, zero_add, LinearMap.comp_apply,
      LinearMap.id_apply] at htz
    have hrz : r (((LinearMap.ker d).subtype.rTensor S) z) = 0 := hz
    rw [← htz, hrz, map_zero]
  · have hey : e y ∈ LinearMap.ker (d.rTensor S) := LinearMap.congr_fun hde y
    rw [hexact_d.linearMap_ker_eq] at hey
    obtain ⟨z, hz⟩ := hey
    refine ⟨z, ?_⟩
    rw [LinearMap.comp_apply, hz]
    simpa using LinearMap.congr_fun hre y

end MesablishviliDuality

/-! ### 3. Ideal extension property, PID & projective converses, and finite counterexample -/

section IdealExtensionAndConverses

universe u

/-- A commutative ring homomorphism `f : R →+* S` satisfies the ring-theoretic ideal extension
property if every ideal `I` of `R` is the contraction `J.comap f` of some ideal `J` of `S`. -/
def HasRingIdealExtension {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) : Prop :=
  ∀ I : Ideal R, ∃ J : Ideal S, J.comap f = I

/-- Definitional expansion of `HasRingIdealExtension`. -/
theorem hasRingIdealExtension_def {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    HasRingIdealExtension f = (∀ I : Ideal R, ∃ J : Ideal S, J.comap f = I) :=
  rfl

/-- Logical equivalence characterization of `HasRingIdealExtension`. -/
@[simp, grind =]
theorem hasRingIdealExtension_iff {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    HasRingIdealExtension f ↔ ∀ I : Ideal R, ∃ J : Ideal S, J.comap f = I :=
  Iff.rfl

/-- A commutative ring homomorphism `f : R →+* S` satisfies `HasRingIdealExtension` if and only if
every ideal `I` of `R` equals the contraction `(Ideal.map f I).comap f` of its extended ideal. -/
theorem hasRingIdealExtension_iff_comap_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) :
    HasRingIdealExtension f ↔ ∀ I : Ideal R, (Ideal.map f I).comap f = I := by
  constructor
  · intro h I
    obtain ⟨J, rfl⟩ := h I
    exact le_antisymm (Ideal.comap_mono (Ideal.map_le_iff_le_comap.mpr le_rfl)) Ideal.le_comap_map
  · exact fun h I ↦ ⟨Ideal.map f I, h I⟩

/-- Every commutative ring homomorphism satisfying `HasRingIdealExtension` is injective. -/
theorem HasRingIdealExtension.injective {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : HasRingIdealExtension f) : Function.Injective f := by
  obtain ⟨J, hJ⟩ := hf ⊥
  refine (RingHom.injective_iff_ker_eq_bot f).mpr (le_bot_iff.mp fun x hx ↦ ?_)
  have hxJ : x ∈ J.comap f := by
    rw [Ideal.mem_comap, RingHom.mem_ker.mp hx]
    exact J.zero_mem
  rwa [hJ] at hxJ

/-- For a commutative `R`-algebra `S` and an ideal `I : Ideal R`, the canonical map
`x ↦ x ⊗ₜ[R] (1 : S)` out of `R ⧸ I` is injective if and only if
`(I.map (algebraMap R S)).comap (algebraMap R S) = I`. -/
theorem injective_quotient_tmul_one_iff_comap_map_eq {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] (I : Ideal R) :
    Function.Injective (fun x : R ⧸ I ↦ x ⊗ₜ[R] (1 : S)) ↔
      (I.map (algebraMap R S)).comap (algebraMap R S) = I := by
  let e : (R ⧸ I) ⊗[R] S ≃ₗ[R] S ⧸ I.map (algebraMap R S) :=
    (TensorProduct.comm R (R ⧸ I) S).trans
      ((Ideal.quotMapEquivTensorQuot S (I := I)).symm.restrictScalars R)
  have he :
      ∀ r : R,
        e (Ideal.Quotient.mk I r ⊗ₜ[R] (1 : S)) =
          Ideal.Quotient.mk (I.map (algebraMap R S)) (algebraMap R S r) := fun r ↦ by
    apply (Ideal.quotMapEquivTensorQuot S (I := I)).injective
    have hsymm :
        (Ideal.quotMapEquivTensorQuot S (I := I))
            (Ideal.Quotient.mk (I.map (algebraMap R S)) (algebraMap R S r)) =
          (1 : S) ⊗ₜ[R] Ideal.Quotient.mk I r := by
      change (algebraMap R S r) ⊗ₜ[R] (1 : R ⧸ I) = (1 : S) ⊗ₜ[R] Ideal.Quotient.mk I r
      rw [Algebra.algebraMap_eq_smul_one, smul_tmul]
      congr 1
      change Ideal.Quotient.mk I (r • (1 : R)) = Ideal.Quotient.mk I r
      simp
    simpa [e] using hsymm.symm
  constructor
  · intro hinj
    refine le_antisymm (fun r hr ↦ ?_) Ideal.le_comap_map
    have hmk0 : Ideal.Quotient.mk (I.map (algebraMap R S)) (algebraMap R S r) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_comap.mp hr)
    have htmul0 : Ideal.Quotient.mk I r ⊗ₜ[R] (1 : S) = 0 :=
      e.injective (by rw [he r, hmk0, map_zero])
    have hr0 : Ideal.Quotient.mk I r = 0 := hinj (by simpa using htmul0)
    exact Ideal.Quotient.eq_zero_iff_mem.mp hr0
  · intro hcomap
    let uMap : R ⧸ I →ₗ[R] (R ⧸ I) ⊗[R] S := tensorUnit (R := R) (S := S) (R ⧸ I)
    change Function.Injective uMap
    refine (injective_iff_map_eq_zero uMap).mpr fun x hx ↦ ?_
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hmk0 : Ideal.Quotient.mk (I.map (algebraMap R S)) (algebraMap R S r) = 0 := by
      rw [← he r]
      exact congrArg e hx
    have hr_mem : r ∈ (I.map (algebraMap R S)).comap (algebraMap R S) :=
      Ideal.mem_comap.mpr (Ideal.Quotient.eq_zero_iff_mem.mp hmk0)
    rw [hcomap] at hr_mem
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hr_mem

/-- Every pure `R`-algebra extension satisfies `HasRingIdealExtension (algebraMap R S)` (and in
particular `algebraMap R S` is injective). -/
theorem hasRingIdealExtension_of_isPureMono {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (hp : (Algebra.linearMap R S).IsPureMono) :
    HasRingIdealExtension (algebraMap R S) := by
  rw [hasRingIdealExtension_iff_comap_map]
  intro I
  exact (injective_quotient_tmul_one_iff_comap_map_eq I).mp
    (isPureMono_algebraLinearMap_iff.mp hp (R ⧸ I))

/-- Over a principal ideal domain `R`, every commutative `R`-algebra `S` satisfying
`HasRingIdealExtension (algebraMap R S)` has pure structure map `Algebra.linearMap R S`. -/
theorem isPureMono_of_hasRingIdealExtension_of_pid {R S : Type u} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [CommRing S] [Algebra R S]
    (hext : HasRingIdealExtension (algebraMap R S)) :
    (Algebra.linearMap R S).IsPureMono := by
  classical
  have hquot :
      ∀ I : Ideal R, Function.Injective (fun x : R ⧸ I ↦ x ⊗ₜ[R] (1 : S)) := fun I ↦
    (injective_quotient_tmul_one_iff_comap_map_eq I).mpr
      ((hasRingIdealExtension_iff_comap_map (algebraMap R S)).mp hext I)
  have hR : Function.Injective (fun r : R ↦ r ⊗ₜ[R] (1 : S)) := by
    intro r₁ r₂ hr
    apply (Submodule.quotEquivOfEqBot (⊥ : Ideal R) rfl).symm.injective
    apply hquot ⊥
    have heq :=
      congrArg
        (TensorProduct.congr (Submodule.quotEquivOfEqBot (⊥ : Ideal R) rfl).symm
          (LinearEquiv.refl R S))
        hr
    simpa using heq
  rw [isPureMono_iff_forall_rTensor_injective_of_finite]
  intro N _ _ _
  have hN_unit : Function.Injective (tensorUnit (R := R) (S := S) N) := by
    obtain ⟨n, ι, _, p, _, e, ⟨equivN⟩⟩ := Module.equiv_free_prod_directSum R N
    refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ equivN.injective ?_
    rw [map_zero]
    change x ⊗ₜ[R] (1 : S) = 0 at hx
    have hprod :
        ((equivN x).1 ⊗ₜ[R] (1 : S), (equivN x).2 ⊗ₜ[R] (1 : S)) = (0, 0) := by
      rw [← TensorProduct.prodLeft_tmul R R (Fin n →₀ R) (⨁ i : ι, R ⧸ (R ∙ p i ^ e i)) S
        (equivN x).1 (equivN x).2 (1 : S), ← LinearEquiv.rTensor_tmul, hx, map_zero, map_zero]
      rfl
    rw [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
    refine ⟨?_, ?_⟩
    · let eFree :=
        ((finsuppLEquivDirectSum R R (Fin n)).rTensor S).trans
          (TensorProduct.directSumLeft R R (fun _ : Fin n ↦ R) S)
      have hfree0 : eFree ((equivN x).1 ⊗ₜ[R] (1 : S)) = 0 := by
        rw [(Prod.mk.inj hprod).1, map_zero]
      apply (finsuppLEquivDirectSum R R (Fin n)).injective
      rw [map_zero]
      ext i
      have hi := congrArg (DirectSum.component R (Fin n) (fun _ ↦ R ⊗[R] S) i) hfree0
      rw [map_zero] at hi
      change TensorProduct.directSumLeft R R (fun _ : Fin n ↦ R) S
        ((finsuppLEquivDirectSum R R (Fin n) (equivN x).1) ⊗ₜ[R] (1 : S)) i = 0 at hi
      rw [TensorProduct.directSumLeft_tmul] at hi
      have hi0 : (finsuppLEquivDirectSum R R (Fin n) (equivN x).1) i = 0 :=
        hR (by simpa using hi)
      exact hi0.trans (map_zero (DirectSum.component R (Fin n) (fun _ ↦ R) i)).symm
    · have htors0 :
          TensorProduct.directSumLeft R R (fun i : ι ↦ R ⧸ (R ∙ p i ^ e i)) S
            ((equivN x).2 ⊗ₜ[R] (1 : S)) = 0 := by
        rw [(Prod.mk.inj hprod).2, map_zero]
      ext i
      have hi :=
        congrArg (DirectSum.component R ι (fun i ↦ (R ⧸ (R ∙ p i ^ e i)) ⊗[R] S) i) htors0
      rw [map_zero] at hi
      change TensorProduct.directSumLeft R R (fun i : ι ↦ R ⧸ (R ∙ p i ^ e i)) S
        ((equivN x).2 ⊗ₜ[R] (1 : S)) i = 0 at hi
      rw [TensorProduct.directSumLeft_tmul] at hi
      have hi0 : (equivN x).2 i = 0 := hquot (R ∙ p i ^ e i) (by simpa using hi)
      exact hi0.trans (map_zero (DirectSum.component R ι (fun i ↦ R ⧸ (R ∙ p i ^ e i)) i)).symm
  intro z₁ z₂ hz
  apply (TensorProduct.lid R N).injective
  apply hN_unit
  have hrTensor_eq :
      ∀ z : R ⊗[R] N,
        (TensorProduct.comm R S N) ((Algebra.linearMap R S).rTensor N z) =
          tensorUnit (R := R) (S := S) N (TensorProduct.lid R N z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul r x =>
      simp [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, smul_tmul]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  rw [← hrTensor_eq z₁, ← hrTensor_eq z₂, hz]

/-- Every flat commutative `R`-algebra `S` satisfying `HasRingIdealExtension (algebraMap R S)` is
faithfully flat over `R`. -/
theorem faithfullyFlat_of_flat_of_hasRingIdealExtension {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] (hext : HasRingIdealExtension (algebraMap R S)) :
    Module.FaithfullyFlat R S where
  submodule_ne_top m hm htop := by
    have hle : m • (⊤ : Submodule R S) ≤ (m.map (algebraMap R S)).restrictScalars R :=
      Submodule.smul_le.mpr fun r hr s _ ↦ by
        rw [Submodule.restrictScalars_mem, Algebra.smul_def]
        exact Ideal.mul_mem_right s _ (Ideal.mem_map_of_mem (algebraMap R S) hr)
    have h1S : (1 : S) ∈ m.map (algebraMap R S) :=
      hle (htop.symm ▸ (Submodule.mem_top : (1 : S) ∈ ⊤))
    have h1R : (1 : R) ∈ (m.map (algebraMap R S)).comap (algebraMap R S) := by
      simpa [Ideal.mem_comap] using h1S
    rw [(hasRingIdealExtension_iff_comap_map (algebraMap R S)).mp hext m] at h1R
    exact hm.ne_top ((Ideal.eq_top_iff_one m).mpr h1R)

/-- Over an arbitrary commutative ring `R`, if `S` is flat over `R` and satisfies
`HasRingIdealExtension (algebraMap R S)`, then `Algebra.linearMap R S` is a pure monomorphism. -/
theorem isPureMono_of_hasRingIdealExtension_of_flat {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] (hext : HasRingIdealExtension (algebraMap R S)) :
    (Algebra.linearMap R S).IsPureMono := by
  have _ : Module.FaithfullyFlat R S := faithfullyFlat_of_flat_of_hasRingIdealExtension hext
  exact isPureMono_of_faithfullyFlat

/-- Fieldhouse's projective converse: if a commutative `R`-algebra `S` is projective as an
`R`-module and satisfies `HasRingIdealExtension (algebraMap R S)`, then `Algebra.linearMap R S` is a
pure monomorphism. -/
theorem isPureMono_of_hasRingIdealExtension_of_projective {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Projective R S] (hext : HasRingIdealExtension (algebraMap R S)) :
    (Algebra.linearMap R S).IsPureMono := by
  have _ : Module.Flat R S := Module.isFlat_iff_flat.mp Module.Projective.isFlat
  exact isPureMono_of_hasRingIdealExtension_of_flat hext

end IdealExtensionAndConverses

/-! ### 4. Concrete finite counterexample: `HasRingIdealExtension` without `IsPureMono` -/

section FiniteCounterexample

/-- The `8`-element local commutative ring `𝔽₂[x, y] / (x², xy, y²)`, realized canonically as the
trivial square-zero extension `TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2)`. -/
abbrev CounterexampleR : Type := TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2)

/-- First square-zero principal ideal `(x)` of `CounterexampleR`, generated by `inr (1, 0)`. -/
def counterexampleIdeal₁ : Ideal CounterexampleR :=
  Ideal.span {TrivSqZeroExt.inr (1, 0)}

/-- Second square-zero principal ideal `(y)` of `CounterexampleR`, generated by `inr (0, 1)`. -/
def counterexampleIdeal₂ : Ideal CounterexampleR :=
  Ideal.span {TrivSqZeroExt.inr (0, 1)}

/-- Diagonal square-zero principal ideal `(x + y)` of `CounterexampleR`, generated by
`inr (1, 1)`. -/
def counterexampleIdeal₃ : Ideal CounterexampleR :=
  Ideal.span {TrivSqZeroExt.inr (1, 1)}

/-- The `64`-element commutative `CounterexampleR`-algebra formed by the product of the quotients
modulo the three `2`-element ideals of `CounterexampleR`. -/
abbrev CounterexampleS : Type :=
  (CounterexampleR ⧸ counterexampleIdeal₁) ×
    (CounterexampleR ⧸ counterexampleIdeal₂) ×
      (CounterexampleR ⧸ counterexampleIdeal₃)

/-- Diagonal commutative ring homomorphism from `CounterexampleR` into `CounterexampleS`. -/
def counterexampleHom : CounterexampleR →+* CounterexampleS :=
  (Ideal.Quotient.mk counterexampleIdeal₁).prod
    ((Ideal.Quotient.mk counterexampleIdeal₂).prod (Ideal.Quotient.mk counterexampleIdeal₃))

/-- The canonical `CounterexampleR`-algebra map into `CounterexampleS` coincides definitionally with
`counterexampleHom`. -/
@[simp]
theorem algebraMap_counterexample_eq :
    algebraMap CounterexampleR CounterexampleS = counterexampleHom :=
  rfl

private theorem zmod2_eq_zero_or_one : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide

private theorem zmod2_prod_cases :
    ∀ v : ZMod 2 × ZMod 2, v = (0, 0) ∨ v = (1, 0) ∨ v = (0, 1) ∨ v = (1, 1) := by decide

private theorem zmod2_prod_add_self : ∀ v : ZMod 2 × ZMod 2, v + v = 0 := by decide

private theorem inr_mul_counterexampleR (v : ZMod 2 × ZMod 2) (y : CounterexampleR) :
    TrivSqZeroExt.inr v * y = TrivSqZeroExt.inr (y.fst • v) :=
  TrivSqZeroExt.ext (by simp) (by simp [op_smul_eq_smul])

private theorem mem_span_inr_iff (v : ZMod 2 × ZMod 2) (x : CounterexampleR) :
    x ∈ Ideal.span ({TrivSqZeroExt.inr v} : Set CounterexampleR) ↔
      x = 0 ∨ x = TrivSqZeroExt.inr v := by
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨y, rfl⟩
    rw [mul_comm, inr_mul_counterexampleR]
    rcases zmod2_eq_zero_or_one y.fst with h0 | h1
    · left; simp [h0]
    · right; simp [h1]
  · rintro (rfl | rfl)
    · exact ⟨0, zero_mul _⟩
    · exact ⟨1, one_mul _⟩

/-- The diagonal ring homomorphism `counterexampleHom : CounterexampleR →+* CounterexampleS`
satisfies the ring-theoretic ideal extension property `HasRingIdealExtension`. -/
theorem hasRingIdealExtension_counterexampleHom : HasRingIdealExtension counterexampleHom := by
  intro I
  by_cases hunit : ∃ x ∈ I, x.fst ≠ 0
  · obtain ⟨x, hxI, hxfst⟩ := hunit
    have hx1 : x.fst = 1 := (zmod2_eq_zero_or_one x.fst).resolve_left hxfst
    have hsq : x * x = 1 :=
      TrivSqZeroExt.ext (by simp [hx1]) (by simp [hx1, zmod2_prod_add_self])
    have hI_top : I = ⊤ := (Ideal.eq_top_iff_one I).mpr (hsq ▸ I.mul_mem_left x hxI)
    exact ⟨⊤, by rw [hI_top]; rfl⟩
  · push Not at hunit
    have hx_inr : ∀ x ∈ I, x = TrivSqZeroExt.inr x.snd := fun x hx ↦
      TrivSqZeroExt.ext (by simp [hunit x hx]) rfl
    have hmem_of_snd : ∀ {x : CounterexampleR} {v : ZMod 2 × ZMod 2},
        x ∈ I → x.snd = v → TrivSqZeroExt.inr v ∈ I := fun {x v} hx hv ↦ by
      have hxv : x = TrivSqZeroExt.inr v := (hx_inr x hx).trans (congrArg TrivSqZeroExt.inr hv)
      exact hxv ▸ hx
    let e₁ : CounterexampleR := TrivSqZeroExt.inr (1, 0)
    let e₂ : CounterexampleR := TrivSqZeroExt.inr (0, 1)
    let e₃ : CounterexampleR := TrivSqZeroExt.inr (1, 1)
    have he₁₂ : e₁ + e₂ = e₃ := TrivSqZeroExt.ext (by decide) (by decide)
    have he₁₃ : e₁ + e₃ = e₂ := TrivSqZeroExt.ext (by decide) (by decide)
    have he₂₃ : e₂ + e₃ = e₁ := TrivSqZeroExt.ext (by decide) (by decide)
    have hall_quad : ∀ v v₁ v₂ : ZMod 2 × ZMod 2,
        v ≠ 0 → v₁ ≠ 0 → v₂ ≠ 0 → v ≠ v₁ → v ≠ v₂ → v₁ ≠ v₂ →
        ∀ w : ZMod 2 × ZMod 2, w = 0 ∨ w = v ∨ w = v₁ ∨ w = v₂ := by decide
    have hsingle_eq : ∀ {v v₁ v₂ : ZMod 2 × ZMod 2},
        v ≠ 0 → v₁ ≠ 0 → v₂ ≠ 0 → v ≠ v₁ → v ≠ v₂ → v₁ ≠ v₂ →
        TrivSqZeroExt.inr v ∈ I → TrivSqZeroExt.inr v₁ ∉ I → TrivSqZeroExt.inr v₂ ∉ I →
        I = Ideal.span {TrivSqZeroExt.inr v} := by
      intro v v₁ v₂ hv0 hv₁0 hv₂0 hvv₁ hvv₂ hv₁v₂ hvI hv₁I hv₂I
      refine le_antisymm (fun x hx ↦ ?_) ((Ideal.span_singleton_le_iff_mem _).mpr hvI)
      rw [mem_span_inr_iff, hx_inr x hx]
      rcases hall_quad v v₁ v₂ hv0 hv₁0 hv₂0 hvv₁ hvv₂ hv₁v₂ x.snd with h0 | hv | hv₁ | hv₂
      · left; rw [h0]; rfl
      · right; rw [hv]
      · exact absurd (hmem_of_snd hx hv₁) hv₁I
      · exact absurd (hmem_of_snd hx hv₂) hv₂I
    by_cases h1 : e₁ ∈ I
    · by_cases h2 : e₂ ∈ I
      · let fstR : CounterexampleR →+* ZMod 2 :=
          (TrivSqZeroExt.fstHom (ZMod 2) (ZMod 2) (ZMod 2 × ZMod 2)).toRingHom
        have hle_ker : counterexampleIdeal₁ ≤ RingHom.ker fstR :=
          (Ideal.span_singleton_le_iff_mem _).mpr rfl
        let F : CounterexampleS →+* ZMod 2 :=
          (Ideal.Quotient.lift counterexampleIdeal₁ fstR hle_ker).comp (RingHom.fst _ _)
        refine ⟨RingHom.ker F, le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ hunit x hx)⟩
        have hxf0 : x.fst = 0 := hx
        rw [show x = TrivSqZeroExt.inr x.snd from TrivSqZeroExt.ext hxf0 rfl]
        rcases zmod2_prod_cases x.snd with h00 | h10 | h01 | h11
        · rw [h00]; exact I.zero_mem
        · rw [h10]; exact h1
        · rw [h01]; exact h2
        · rw [h11]; change e₃ ∈ I; rw [← he₁₂]; exact I.add_mem h1 h2
      · by_cases h3 : e₃ ∈ I
        · exact absurd (he₁₃ ▸ I.add_mem h1 h3) h2
        · refine ⟨RingHom.ker (RingHom.fst _ _), ?_⟩
          have hI : I = counterexampleIdeal₁ :=
            hsingle_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              h1 h2 h3
          rw [hI]
          ext x
          exact Ideal.Quotient.eq_zero_iff_mem
    · by_cases h2 : e₂ ∈ I
      · by_cases h3 : e₃ ∈ I
        · exact absurd (he₂₃ ▸ I.add_mem h2 h3) h1
        · refine ⟨RingHom.ker ((RingHom.fst _ _).comp (RingHom.snd _ _)), ?_⟩
          have hI : I = counterexampleIdeal₂ :=
            hsingle_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              h2 h1 h3
          rw [hI]
          ext x
          exact Ideal.Quotient.eq_zero_iff_mem
      · by_cases h3 : e₃ ∈ I
        · refine ⟨RingHom.ker ((RingHom.snd _ _).comp (RingHom.snd _ _)), ?_⟩
          have hI : I = counterexampleIdeal₃ :=
            hsingle_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              h3 h1 h2
          rw [hI]
          ext x
          exact Ideal.Quotient.eq_zero_iff_mem
        · have hI_bot : I = ⊥ := by
            refine le_bot_iff.mp fun x hx ↦ ?_
            rcases zmod2_prod_cases x.snd with h00 | h10 | h01 | h11
            · rw [hx_inr x hx, h00]; rfl
            · exact absurd (hmem_of_snd hx h10) h1
            · exact absurd (hmem_of_snd hx h01) h2
            · exact absurd (hmem_of_snd hx h11) h3
          refine ⟨⊥, ?_⟩
          rw [hI_bot]
          refine le_bot_iff.mp fun x hx ↦ ?_
          have hx123 :
              x ∈ counterexampleIdeal₁ ∧ x ∈ counterexampleIdeal₂ ∧ x ∈ counterexampleIdeal₃ := by
            simpa [counterexampleHom, Prod.ext_iff, Ideal.Quotient.eq_zero_iff_mem] using hx
          rcases (mem_span_inr_iff (1, 0) x).mp hx123.1 with rfl | rfl
          · rfl
          · rcases (mem_span_inr_iff (0, 1) (TrivSqZeroExt.inr (1, 0))).mp hx123.2.1 with h0 | h01
            · exact h0
            · have hc := congrArg (fun z : CounterexampleR ↦ z.snd.1) h01
              simp at hc

/-- The diagonal ring homomorphism `counterexampleHom : CounterexampleR →+* CounterexampleS` is
injective. -/
theorem counterexampleHom_injective : Function.Injective counterexampleHom :=
  hasRingIdealExtension_counterexampleHom.injective

/-- Although `counterexampleHom` is injective and satisfies `HasRingIdealExtension`, the induced
`CounterexampleR`-linear structure map `Algebra.linearMap CounterexampleR CounterexampleS` is not a
pure monomorphism. -/
theorem not_isPureMono_counterexample :
    ¬ (Algebra.linearMap CounterexampleR CounterexampleS).IsPureMono := by
  intro hp
  let e₁ : CounterexampleR := TrivSqZeroExt.inr (1, 0)
  let e₂ : CounterexampleR := TrivSqZeroExt.inr (0, 1)
  let e₃ : CounterexampleR := TrivSqZeroExt.inr (1, 1)
  let u : CounterexampleR →ₗ[CounterexampleR] CounterexampleS :=
    Algebra.linearMap CounterexampleR CounterexampleS
  let f : (Fin 3 → CounterexampleR) →ₗ[CounterexampleR] (Fin 2 → CounterexampleR) :=
    { toFun := fun v j ↦
        match j with
        | 0 => v 0 * e₁ + v 2 * e₃
        | 1 => v 1 * e₂ + v 2 * e₃
      map_add' := fun v₁ v₂ ↦ by funext j; fin_cases j <;> simp <;> ring
      map_smul' := fun r v ↦ by funext j; fin_cases j <;> simp [smul_eq_mul] <;> ring }
  let g : (Fin 3 → CounterexampleR) →ₗ[CounterexampleR] CounterexampleR :=
    { toFun := fun v ↦ v 0 * e₁ + v 1 * e₂ + v 2 * e₃
      map_add' := fun v₁ v₂ ↦ by simp; ring
      map_smul' := fun r v ↦ by simp [smul_eq_mul]; ring }
  let s₀ : CounterexampleS := (0, 1, 1)
  let s₁ : CounterexampleS := (1, 0, 1)
  let h : (Fin 2 → CounterexampleR) →ₗ[CounterexampleR] CounterexampleS :=
    { toFun := fun w ↦ w 0 • s₀ + w 1 • s₁
      map_add' := fun w₁ w₂ ↦ by simp [add_smul]; abel
      map_smul' := fun r w ↦ by simp [mul_smul, smul_add] }
  have hs₀ : u e₁ * s₀ = u e₁ := by
    have hm₁ : Ideal.Quotient.mk counterexampleIdeal₁ e₁ = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self e₁)
    ext <;> simp [u, counterexampleHom, s₀, hm₁]
  have hs₁ : u e₂ * s₁ = u e₂ := by
    have hm₂ : Ideal.Quotient.mk counterexampleIdeal₂ e₂ = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self e₂)
    ext <;> simp [u, counterexampleHom, s₁, hm₂]
  have hs₂ : u e₃ * (s₀ + s₁) = u e₃ := by
    have hm₃ : Ideal.Quotient.mk counterexampleIdeal₃ e₃ = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self e₃)
    ext <;> simp [u, counterexampleHom, s₀, s₁, hm₃]
  have hfg : h.comp f = u.comp g := by
    refine LinearMap.ext fun v ↦ ?_
    change (v 0 * e₁ + v 2 * e₃) • s₀ + (v 1 * e₂ + v 2 * e₃) • s₁ =
      counterexampleHom (v 0 * e₁ + v 1 * e₂ + v 2 * e₃)
    simp_rw [Algebra.smul_def, algebraMap_counterexample_eq, map_add, map_mul]
    have key :
        (counterexampleHom (v 0) * counterexampleHom e₁ +
            counterexampleHom (v 2) * counterexampleHom e₃) * s₀ +
          (counterexampleHom (v 1) * counterexampleHom e₂ +
            counterexampleHom (v 2) * counterexampleHom e₃) * s₁ =
        counterexampleHom (v 0) * (u e₁ * s₀) + counterexampleHom (v 1) * (u e₂ * s₁) +
          counterexampleHom (v 2) * (u e₃ * (s₀ + s₁)) := by
      change _ = counterexampleHom (v 0) * (counterexampleHom e₁ * s₀) +
        counterexampleHom (v 1) * (counterexampleHom e₂ * s₁) +
        counterexampleHom (v 2) * (counterexampleHom e₃ * (s₀ + s₁)); ring
    rw [key, hs₀, hs₁, hs₂]; rfl
  obtain ⟨h₀, hh₀⟩ := hp.2 f g ⟨h, hfg⟩
  let r₀ : CounterexampleR := h₀ (Pi.single 0 1)
  let r₁ : CounterexampleR := h₀ (Pi.single 1 1)
  have hh₀_apply : ∀ w : Fin 2 → CounterexampleR, h₀ w = w 0 * r₀ + w 1 * r₁ := fun w ↦ by
    have hw : w = w 0 • Pi.single 0 1 + w 1 • Pi.single 1 1 := by funext j; fin_cases j <;> simp
    conv_lhs => rw [hw]
    simp [r₀, r₁, smul_eq_mul]
  have eq₀ : e₁ * r₀ = e₁ := by
    have h0 := LinearMap.congr_fun hh₀ (Pi.single 0 1)
    rw [LinearMap.comp_apply, hh₀_apply] at h0; simpa [f, g] using h0
  have eq₁ : e₂ * r₁ = e₂ := by
    have h1 := LinearMap.congr_fun hh₀ (Pi.single 1 1)
    rw [LinearMap.comp_apply, hh₀_apply] at h1; simpa [f, g] using h1
  have eq₂ : e₃ * (r₀ + r₁) = e₃ := by
    have h2 := LinearMap.congr_fun hh₀ (Pi.single 2 1)
    rw [LinearMap.comp_apply, hh₀_apply] at h2
    have h2' : e₃ * r₀ + e₃ * r₁ = e₃ := by simpa [f, g] using h2
    rwa [← mul_add] at h2'
  have hr₀_fst : r₀.fst = 1 := by
    simpa [e₁, inr_mul_counterexampleR] using congrArg (fun z : CounterexampleR ↦ z.snd.1) eq₀
  have hr₁_fst : r₁.fst = 1 := by
    simpa [e₂, inr_mul_counterexampleR] using congrArg (fun z : CounterexampleR ↦ z.snd.2) eq₁
  have hbad := congrArg (fun z : CounterexampleR ↦ z.snd.1) eq₂
  simp only [e₃, inr_mul_counterexampleR, TrivSqZeroExt.snd_inr, Prod.smul_fst,
    TrivSqZeroExt.fst_add, hr₀_fst, hr₁_fst, smul_eq_mul, mul_one] at hbad
  exact absurd hbad (by decide)

/-- Existence of a finite injective commutative ring extension satisfying `HasRingIdealExtension`
whose underlying module homomorphism is not a pure monomorphism. -/
theorem exists_hasRingIdealExtension_not_isPureMono :
    ∃ (R S : Type) (_ : CommRing R) (_ : CommRing S) (_ : Algebra R S),
      Function.Injective (algebraMap R S) ∧
        HasRingIdealExtension (algebraMap R S) ∧
        ¬ (Algebra.linearMap R S).IsPureMono :=
  ⟨CounterexampleR, CounterexampleS, inferInstance, inferInstance, inferInstance,
    counterexampleHom_injective, hasRingIdealExtension_counterexampleHom,
    not_isPureMono_counterexample⟩

end FiniteCounterexample

/-! ### 5. Failure of the amalgamation property in commutative and associative unital rings -/

section AmalgamationFailure

universe u

/-- Two-element symmetric `ℤ`-bimodule `ℤ / 2ℤ` used to form the trivial square-zero extension
`TrivSqZeroExt ℤ AmalgamationMod`. -/
def AmalgamationMod : Type := ZMod 2

/-- Additive group structure on `AmalgamationMod`. -/
instance : AddCommGroup AmalgamationMod := inferInstanceAs (AddCommGroup (ZMod 2))

/-- Left `ℤ`-module structure on `AmalgamationMod`. -/
instance : Module ℤ AmalgamationMod := inferInstanceAs (Module ℤ (ZMod 2))

/-- Right `ℤ`-module structure on `AmalgamationMod`. -/
instance : Module ℤᵐᵒᵖ AmalgamationMod :=
  Module.compHom AmalgamationMod (RingEquiv.toOpposite ℤ).symm.toRingHom

/-- Centrality of the `ℤ`-bimodule action on `AmalgamationMod`. -/
instance : IsCentralScalar ℤ AmalgamationMod := ⟨fun _ _ ↦ rfl⟩

/-- First leg `ℤ ⊕ (ℤ / 2ℤ)` of the commutative ring amalgamation counterexample span over `ℤ`. -/
abbrev AmalgamationSpanA₁ : Type := TrivSqZeroExt ℤ AmalgamationMod

/-- Canonical injective ring homomorphism `ℤ →+* TrivSqZeroExt ℤ AmalgamationMod`. -/
def amalgamationInl₁ : ℤ →+* AmalgamationSpanA₁ := TrivSqZeroExt.inlHom ℤ AmalgamationMod

/-- Canonical injective ring homomorphism `ℤ →+* ℚ`. -/
def amalgamationInl₂ : ℤ →+* ℚ := Int.castRingHom ℚ

/-- For any associative unital ring `C` receiving ring homomorphisms `g₁ : AmalgamationSpanA₁ →+* C`
and `g₂ : ℚ →+* C` that agree on `ℤ`, `g₁` kills the nonzero `2`-torsion square-zero element
`inr 1` and is therefore not injective. -/
theorem not_injective_of_commutes_amalgamationSpan {C : Type u} [Ring C]
    (g₁ : AmalgamationSpanA₁ →+* C) (g₂ : ℚ →+* C)
    (hcomm : g₁.comp amalgamationInl₁ = g₂.comp amalgamationInl₂) :
    ¬ Function.Injective g₁ := by
  intro hg₁
  let m₁ : AmalgamationMod := (1 : ZMod 2)
  let ε : AmalgamationSpanA₁ := TrivSqZeroExt.inr m₁
  have hε_ne : ε ≠ 0 := fun h0 ↦ by
    have hc : (1 : ZMod 2) = 0 := congrArg TrivSqZeroExt.snd h0
    exact absurd hc (by decide)
  have h2ε : amalgamationInl₁ 2 * ε = 0 := by
    change TrivSqZeroExt.inl (2 : ℤ) * TrivSqZeroExt.inr m₁ = 0
    have h20 : (2 : ℤ) • m₁ = 0 := by change (2 : ℤ) • (1 : ZMod 2) = (0 : ZMod 2); decide
    rw [TrivSqZeroExt.inl_mul_inr, h20, TrivSqZeroExt.inr_zero]
  have hg₁_two : g₁ (amalgamationInl₁ 2) = g₂ 2 := by
    have hc := RingHom.congr_fun hcomm 2
    rw [RingHom.comp_apply, RingHom.comp_apply] at hc; exact hc
  have hhalf_two : g₂ (2⁻¹ : ℚ) * g₂ 2 = 1 := by
    rw [← map_mul, inv_mul_cancel₀ (by norm_num : (2 : ℚ) ≠ 0), map_one]
  have hg₁_ε : g₁ ε = g₁ 0 := by
    calc
      g₁ ε = 1 * g₁ ε := (one_mul _).symm
      _ = (g₂ (2⁻¹ : ℚ) * g₂ 2) * g₁ ε := by rw [hhalf_two]
      _ = g₂ (2⁻¹ : ℚ) * (g₁ (amalgamationInl₁ 2) * g₁ ε) := by rw [← hg₁_two, mul_assoc]
      _ = g₂ (2⁻¹ : ℚ) * g₁ (amalgamationInl₁ 2 * ε) := by rw [← map_mul]
      _ = g₂ (2⁻¹ : ℚ) * g₁ 0 := by rw [h2ε]
      _ = 0 := by rw [map_zero, mul_zero]
      _ = g₁ 0 := (map_zero g₁).symm
  exact hε_ne (hg₁ hg₁_ε)

/-- The variety of commutative associative unital rings (and even associative unital rings) fails
the amalgamation property: there exist commutative rings `B, A₁, A₂` and injective ring
homomorphisms `m₁ : B →+* A₁` and `m₂ : B →+* A₂` admitting no injective amalgamated completion into
any associative unital ring `C`. -/
theorem exists_commRing_amalgamation_failure :
    ∃ (B A₁ A₂ : Type) (_ : CommRing B) (_ : CommRing A₁) (_ : CommRing A₂)
      (m₁ : B →+* A₁) (m₂ : B →+* A₂),
      Function.Injective m₁ ∧ Function.Injective m₂ ∧
        ∀ (C : Type u) [Ring C] (g₁ : A₁ →+* C) (g₂ : A₂ →+* C),
          g₁.comp m₁ = g₂.comp m₂ → ¬ Function.Injective g₁ :=
  ⟨ℤ, AmalgamationSpanA₁, ℚ, inferInstance, inferInstance, inferInstance,
    amalgamationInl₁, amalgamationInl₂, TrivSqZeroExt.inl_injective, Int.cast_injective,
    fun _ _ g₁ g₂ hcomm ↦ not_injective_of_commutes_amalgamationSpan g₁ g₂ hcomm⟩

end AmalgamationFailure

end Papers.arxiv_2308_04747
