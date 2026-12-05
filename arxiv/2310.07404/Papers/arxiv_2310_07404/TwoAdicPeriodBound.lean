module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minchan Kang, "Integral periodic orbits on
   affine spaces", arXiv:2310.07404 (v1), https://arxiv.org/abs/2310.07404v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2310_07404.OrbitCotangent
public import Papers.arxiv_2310_07404.TwoAdicPlaneExclusion

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# 2-Adic Exponent Bounds via Fakhruddin's Local Algebra Theorem

Combines the cotangent space intertwining (`orbit_cotangent_intertwine`), the block upper-triangular
order bounds (`cotangentLiftMap_three_mul_g_eq`, `cotangentLiftMap_pow_eq_one_of_geom_zero`),
Fakhruddin's local algebra rank bound (`fakhruddin_local_algebra_rank_bound`), and the $N = 2$
second-order Jacobian exclusion (`twoAdic_plane_period_ne_eight`) to bound the `2`-adic valuation
of periodic orbit lengths of integral affine endomorphisms.

## Main declarations

* `Papers.arxiv_2310_07404.fakhruddin_suborbit_bound`: sub-orbit restriction to `2 ^ (j - s)`
  points when `σ ^ (2 ^ s)` acts trivially on `CotangentSpace A`, yielding `j ≤ s + 1`.
* `Papers.arxiv_2310_07404.twoAdic_exponent_le_of_idempotent_odd_pow`: when `D̃ ^ r` is
  idempotent for an odd integer `r`, a `2 ^ j`-periodic integral orbit at `0` satisfies `j ≤ 2`.
* `Papers.arxiv_2310_07404.matrixOrderG_two_pow_three_geom_zero`: at `N = 3` and `p = 2`, if
  `matrixOrderG D̃ = 4`, then `D̃ ^ 4 = 1` and `1 + D̃ + D̃ ^ 2 + D̃ ^ 3 = 0`.
* `Papers.arxiv_2310_07404.twoAdic_exponent_le_of_fixed_mod_two`: proves `ord_2(d) + e ≤ N`
  unconditionally for every `N ≥ 2` and every endomorphism fixing `0 mod 2`.

## Source correspondence

* Section 3 (`A Tighter Upper Bound`, , lines 302–320 of
  `main.tex`, `arXiv:2310.07404v1`).

## Formalization Notes

In Section 3 (, lines 312–318), the proof assumes `h ∣ g(D̃)` rather than
`h ∣ 2 g(D̃)`, yielding `k ≤ 1` (`j ≤ e₀ + 1`) rather than `k ≤ 2` (`j ≤ e₀ + 2`). Combining the
sharp cotangent bound `j ≤ e₀ + 2` with `matrixOrderG_two_pow_three_geom_zero` at `N = 3` and
`twoAdic_plane_period_ne_eight` at `N = 2` establishes `ord_2(d) + e ≤ N` unconditionally for
every `N ≥ 2`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.AffineSpace
open PaperLib.AlgebraicGeometry.AffineSpace
open scoped Matrix BigOperators

namespace Papers.arxiv_2310_07404

open scoped Papers.arxiv_2310_07404

section SuborbitRestriction

private lemma isIdempotentElem_transpose_pow {N : ℕ}
    (D : Matrix (Fin N) (Fin N) (ZMod 2)) {r : ℕ} (hidemp : IsIdempotentElem (D ^ r)) :
    IsIdempotentElem ((Dᵀ) ^ r) := by
  change (Dᵀ) ^ r * (Dᵀ) ^ r = (Dᵀ) ^ r
  rw [← Matrix.transpose_pow, ← Matrix.transpose_mul, hidemp.eq]

private lemma orbit_pts_injective {N j : ℕ}
    (g : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (hper : primitivePeriod (endoPointStep g) (zeroSection (Fin N) (Spec (.of ℤ))) = 2 ^ j) :
    Function.Injective (fun i : Fin (2 ^ j) ↦
      affPointEquiv N ℤ_[2] ((endoPointOverStep (padicIntEndo 2 N g))^[i.1]
        (padicIntPoint 2 N (zeroSection (Fin N) (Spec (.of ℤ)))))) := by
  set g₂ := padicIntEndo 2 N g
  set P₂ := padicIntPoint 2 N (zeroSection (Fin N) (Spec (.of ℤ)))
  have hp2 : primitivePeriod (endoPointOverStep g₂) P₂ = 2 ^ j := by
    rw [primitivePeriod_padicInt_eq]; exact hper
  have hinj_Iio : Set.InjOn (fun k ↦ (endoPointOverStep g₂)^[k] P₂) (Set.Iio (2 ^ j)) := by
    rw [← hp2, primitivePeriod_def]
    exact Function.iterate_injOn_Iio_minimalPeriod
  intro i₁ i₂ h
  have hpt : (endoPointOverStep g₂)^[i₁.1] P₂ = (endoPointOverStep g₂)^[i₂.1] P₂ :=
    (affPointEquiv N ℤ_[2]).injective h
  exact Fin.ext (hinj_Iio i₁.2 i₂.2 hpt)

private lemma cotangentMap_surjective_of_surjective {R S : Type*}
    [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
    (f : R →+* S) [IsLocalHom f] (hf : Function.Surjective f) :
    Function.Surjective (localCotangentMap f) := by
  intro w
  obtain ⟨y, rfl⟩ := (IsLocalRing.maximalIdeal S).toCotangent_surjective w
  obtain ⟨x, hx⟩ := hf y.1
  have hy := y.2
  have hx_mem : x ∈ IsLocalRing.maximalIdeal R := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hy ⊢
    intro hu
    apply hy
    rw [← hx]
    exact hu.map f
  refine ⟨IsLocalRing.toCotangentSpace R ⟨x, hx_mem⟩, ?_⟩
  rw [localCotangentMap_toCotangentSpace]
  exact congrArg (IsLocalRing.toCotangentSpace S) (Subtype.ext hx)

private lemma isLocalHom_pow {R : Type*} [CommRing R]
    (f : R →+* R) [IsLocalHom f] (t : ℕ) : IsLocalHom (f ^ t) := by
  induction t with
  | zero =>
    rw [pow_zero]
    change IsLocalHom (RingHom.id R)
    exact inferInstance
  | succ t iht =>
    rw [pow_succ']
    exact @RingHom.isLocalHom_comp _ _ _ _ _ _ _ _ ‹IsLocalHom f› iht

private lemma cotangentSpace_map_congr {R S : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] {f g : R →+* S} (hfg : f = g)
    (hf : IsLocalHom f) (hg : IsLocalHom g) (v : IsLocalRing.CotangentSpace R) :
    localCotangentMap f v = localCotangentMap g v := by
  subst hfg; rfl

private lemma suborbit_idx_lt {j s : ℕ} (hsj : s < j) (k : Fin (2 ^ (j - s))) :
    2 ^ s * k.1 < 2 ^ j := by
  have hpow_split : 2 ^ j = 2 ^ s * 2 ^ (j - s) := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt hsj)]
  rw [hpow_split]
  exact Nat.mul_lt_mul_of_pos_left k.2 (Nat.two_pow_pos s)

private lemma suborbit_subalgebra_bound {N j s : ℕ} [NeZero (2 ^ j)] (hsj : s < j)
    (pts : Fin (2 ^ j) → (Fin N → ℤ_[2]))
    (hpts_inj : Function.Injective pts)
    (F : Fin N → MvPolynomial (Fin N) ℤ_[2])
    (hstep' : ∀ k : Fin (2 ^ (j - s)),
      pts ⟨(2 ^ s * k.1 + 2 ^ s) % 2 ^ j, Nat.mod_lt _ (Nat.two_pow_pos j)⟩ =
      fun c ↦ MvPolynomial.eval (pts ⟨2 ^ s * k.1, suborbit_idx_lt hsj k⟩) (F c))
    (hdiv' : ∀ (k : Fin (2 ^ (j - s))) (c : Fin N),
      (2 : ℤ_[2]) ∣ pts ⟨2 ^ s * k.1, suborbit_idx_lt hsj k⟩ c)
    (hloc : IsLocalRing (orbitSubalgebra pts))
    (hpres : ∀ x ∈ orbitSubalgebra pts,
      cyclicPermAlgEquiv ℤ_[2] (2 ^ j) x ∈ orbitSubalgebra pts)
    (htriv_s : ∀ v : @IsLocalRing.CotangentSpace _ _ hloc,
      (@localCotangentMap _ _ _ hloc _ hloc
        (restrictCyclicPerm _ hpres : _ →+* _) inferInstance)^[2 ^ s] v = v) :
    j ≤ s + 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpow_split : 2 ^ j = 2 ^ s * 2 ^ (j - s) := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt hsj)]
  let A := orbitSubalgebra pts
  let idx : Fin (2 ^ (j - s)) → Fin (2 ^ j) := fun k ↦ ⟨2 ^ s * k.1, suborbit_idx_lt hsj k⟩
  let pts' : Fin (2 ^ (j - s)) → (Fin N → ℤ_[2]) := fun k ↦ pts (idx k)
  let A' := orbitSubalgebra pts'
  have hidx_inj : Function.Injective idx := by
    intro k₁ k₂ h
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos s) (congrArg Fin.val h))
  have hpts'_inj : Function.Injective pts' := hpts_inj.comp hidx_inj
  have hloc' : IsLocalRing A' := isLocalRing_orbitSubalgebra pts' hdiv'
  have hrank' : Module.finrank ℤ_[2] A' = 2 ^ (j - s) := finrank_orbitSubalgebra pts' hpts'_inj
  have hstep_pts' : ∀ k : Fin (2 ^ (j - s)),
      pts' (k + 1) = fun c ↦ MvPolynomial.eval (pts' k) (F c) := by
    intro k
    have hk1_mod : (k + 1).1 = (k.1 + 1) % 2 ^ (j - s) := by
      have h1 : (1 : Fin (2 ^ (j - s))).1 = 1 % 2 ^ (j - s) := Fin.val_one' _
      have hgt1 : 1 < 2 ^ (j - s) := Nat.one_lt_two_pow (by omega)
      rw [Fin.val_add, h1, Nat.mod_eq_of_lt hgt1]
    have hidx_eq : idx (k + 1) =
        ⟨(2 ^ s * k.1 + 2 ^ s) % 2 ^ j, Nat.mod_lt _ (Nat.two_pow_pos j)⟩ := by
      refine Fin.ext ?_
      dsimp only [idx]
      rw [hk1_mod, hpow_split, ← Nat.mul_mod_mul_left, Nat.mul_add_one]
    dsimp only [pts']
    rw [hidx_eq]
    exact hstep' k
  have hpres' : ∀ x ∈ A', cyclicPermAlgEquiv ℤ_[2] (2 ^ (j - s)) x ∈ A' :=
    orbitSubalgebra_mem_cyclicPerm pts' F hstep_pts'
  let res : A →+* A' :=
    { toFun := fun a ↦ ⟨fun k ↦ a.1 (idx k), by
        rcases a.2 with ⟨Q, hQ⟩
        refine ⟨Q, funext fun k ↦ ?_⟩
        exact congrFun hQ (idx k)⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl }
  have hres_surj : Function.Surjective res := by
    rintro ⟨_, Q, rfl⟩
    exact ⟨⟨orbitEvalAlgHom pts Q, ⟨Q, rfl⟩⟩, Subtype.ext rfl⟩
  have hres_local : IsLocalHom res := by
    refine ⟨fun a ha ↦ by_contra fun hnu ↦ ?_⟩
    have hmem : a ∈ IsLocalRing.maximalIdeal A :=
      (IsLocalRing.mem_maximalIdeal a).mpr hnu
    rw [mem_maximalIdeal_of_forall_dvd_sub (p := 2) A] at hmem
    have hmem' : res a ∈ IsLocalRing.maximalIdeal A' := by
      rw [mem_maximalIdeal_of_forall_dvd_sub (p := 2) A']
      intro k
      exact hmem (idx k)
    exact ((IsLocalRing.mem_maximalIdeal (res a)).mp hmem') ha
  let σA : A →+* A := (restrictCyclicPerm A hpres : A →+* A)
  let σA' : A' →+* A' := (restrictCyclicPerm A' hpres' : A' →+* A')
  have hσA : ∀ y : A, (σA y).1 = fun m ↦ y.1 (m + 1) := fun _ ↦ rfl
  have hcomm_res : ∀ a : A, res ((σA^[2 ^ s]) a) = σA' (res a) := by
    intro a
    refine Subtype.ext (funext fun k ↦ ?_)
    have hshift : ∀ (t : ℕ) (x : A),
        ((σA^[t]) x).1 = fun i : Fin (2 ^ j) ↦
          x.1 (i + ⟨t % 2 ^ j, Nat.mod_lt t (Nat.two_pow_pos j)⟩) := by
      intro t
      induction t with
      | zero =>
        intro x; ext i
        have hz : (⟨0 % 2 ^ j, Nat.mod_lt 0 (Nat.two_pow_pos j)⟩ : Fin (2 ^ j)) = 0 :=
          Fin.ext (Nat.zero_mod _)
        rw [Function.iterate_zero_apply, hz, add_zero]
      | succ t iht =>
        intro x
        rw [Function.iterate_succ_apply']
        refine funext fun i ↦ ?_
        rw [hσA, iht]
        dsimp only
        refine congrArg x.1 (Fin.ext ?_)
        have h1 : (1 : Fin (2 ^ j)).1 = 1 % 2 ^ j := Fin.val_one' _
        simp only [Fin.val_add, h1, Nat.add_mod_mod, Nat.mod_add_mod]
        congr 1; omega
    change ((σA^[2 ^ s]) a).1 (idx k) = a.1 (idx (k + 1))
    rw [hshift (2 ^ s) a]
    have h2s_lt : 2 ^ s < 2 ^ j := Nat.pow_lt_pow_right (by decide) hsj
    change a.1 (idx k + ⟨2 ^ s % 2 ^ j, Nat.mod_lt _ (Nat.two_pow_pos j)⟩) = a.1 (idx (k + 1))
    refine congrArg a.1 (Fin.ext ?_)
    have hk1_mod : (k + 1).1 = (k.1 + 1) % 2 ^ (j - s) := by
      have h1 : (1 : Fin (2 ^ (j - s))).1 = 1 % 2 ^ (j - s) := Fin.val_one' _
      have hgt1 : 1 < 2 ^ (j - s) := Nat.one_lt_two_pow (by omega)
      rw [Fin.val_add, h1, Nat.mod_eq_of_lt hgt1]
    dsimp only [idx]
    have hmod2s : (⟨2 ^ s % 2 ^ j, Nat.mod_lt _ (Nat.two_pow_pos j)⟩ : Fin (2 ^ j)).1 = 2 ^ s :=
      Nat.mod_eq_of_lt h2s_lt
    rw [Fin.val_add, hmod2s, hk1_mod]
    dsimp only
    rw [hpow_split, ← Nat.mul_mod_mul_left, Nat.mul_add_one]
  have hpow_iter : ∀ (t : ℕ) (x : A), (σA ^ t) x = (⇑σA)^[t] x := by
    intro t
    induction t with
    | zero => intro x; rfl
    | succ t iht =>
      intro x
      rw [pow_succ', Function.iterate_succ_apply']
      change σA ((σA ^ t) x) = σA ((⇑σA)^[t] x)
      rw [iht]
  have hres_comp : res.comp (σA ^ (2 ^ s)) = σA'.comp res := by
    refine RingHom.ext fun a ↦ Subtype.ext (funext fun k ↦ ?_)
    dsimp only [RingHom.comp_apply]
    rw [hpow_iter]
    exact congrArg (fun y : A' ↦ y.1 k) (hcomm_res a)
  have hloc_pow : ∀ t : ℕ, IsLocalHom (σA ^ t) := @isLocalHom_pow A _ σA inferInstance
  have htriv' : ∀ w : @IsLocalRing.CotangentSpace A' _ hloc',
      @localCotangentMap A' A' _ hloc' _ hloc' σA' inferInstance w = w := by
    intro w
    obtain ⟨v, rfl⟩ :=
      @cotangentMap_surjective_of_surjective A A' _ hloc _ hloc' res hres_local hres_surj w
    have hmap_pow : ∀ (t : ℕ) (u : @IsLocalRing.CotangentSpace A _ hloc),
        (@localCotangentMap A A _ hloc _ hloc σA inferInstance)^[t] u =
          @localCotangentMap A A _ hloc _ hloc (σA ^ t) (hloc_pow t) u := by
      intro t
      induction t with
      | zero =>
        intro u
        simp only [Function.iterate_zero_apply]
        refine Eq.trans ?_ (@cotangentSpace_map_congr A A _ hloc _ hloc
          (RingHom.id A) (σA ^ 0) (pow_zero σA).symm
          inferInstance (hloc_pow 0) u)
        rw [@localCotangentMap_id A _ hloc]; rfl
      | succ t iht =>
        intro u
        have hcomp := @localCotangentMap_comp A A A _ hloc _ hloc _ hloc
          (σA ^ t) σA (hloc_pow t) inferInstance
        rw [Function.iterate_succ_apply', iht, ← LinearMap.comp_apply, ← hcomp]
        exact @cotangentSpace_map_congr A A _ hloc _ hloc
          (σA.comp (σA ^ t)) (σA ^ (t + 1)) (pow_succ' σA t).symm
          (@RingHom.isLocalHom_comp _ _ _ _ _ _ _ _ inferInstance (hloc_pow t))
          (hloc_pow (t + 1)) u
    have hloc1 : IsLocalHom (res.comp (σA ^ (2 ^ s))) :=
      @RingHom.isLocalHom_comp _ _ _ _ _ _ _ _ hres_local (hloc_pow (2 ^ s))
    have hloc2 : IsLocalHom (σA'.comp res) :=
      @RingHom.isLocalHom_comp _ _ _ _ _ _ _ _ inferInstance hres_local
    have h1 := @localCotangentMap_comp A A A' _ hloc _ hloc _ hloc'
      (σA ^ (2 ^ s)) res (hloc_pow (2 ^ s)) hres_local
    have h2 := @localCotangentMap_comp A A' A' _ hloc _ hloc' _ hloc'
      res σA' hres_local inferInstance
    have hcomp_eq : @localCotangentMap A A' _ hloc _ hloc'
        (res.comp (σA ^ (2 ^ s))) hloc1 v =
        @localCotangentMap A A' _ hloc _ hloc' (σA'.comp res) hloc2 v := by
      revert hloc1 hloc2
      rw [hres_comp]
      intro hloc1 hloc2
      rfl
    rw [h1, h2] at hcomp_eq
    dsimp only [LinearMap.comp_apply] at hcomp_eq
    rw [← hmap_pow (2 ^ s) v, htriv_s v] at hcomp_eq
    exact hcomp_eq.symm
  have hfak :=
    (@fakhruddin_local_algebra_rank_bound 2 (j - s) _ A' hloc' hrank' hpres' htriv').2 rfl
  omega

/-- If `s < j` and `σ ^ (2 ^ s)` acts trivially on `CotangentSpace A` of the `2 ^ j`-orbit algebra
`A`, then restricting to the `2 ^ (j - s)` sub-orbit and applying Fakhruddin's theorem at `p = 2`
forces `j ≤ s + 1`. -/
lemma fakhruddin_suborbit_bound {N j s : ℕ} [NeZero (2 ^ j)] (hsj : s < j)
    (g : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (hper : primitivePeriod (endoPointStep g) (zeroSection (Fin N) (Spec (.of ℤ))) = 2 ^ j)
    (hmod : ∀ c : Fin N, (2 : ℤ) ∣ intPointEquiv N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ g) c)
    (hloc : IsLocalRing (orbitSubalgebra (fun i : Fin (2 ^ j) ↦
      affPointEquiv N ℤ_[2] ((endoPointOverStep (padicIntEndo 2 N g))^[i.1]
        (padicIntPoint 2 N (zeroSection (Fin N) (Spec (.of ℤ))))))))
    (hpres : ∀ x ∈ orbitSubalgebra (fun i : Fin (2 ^ j) ↦
      affPointEquiv N ℤ_[2] ((endoPointOverStep (padicIntEndo 2 N g))^[i.1]
        (padicIntPoint 2 N (zeroSection (Fin N) (Spec (.of ℤ)))))),
      cyclicPermAlgEquiv ℤ_[2] (2 ^ j) x ∈ orbitSubalgebra (fun i : Fin (2 ^ j) ↦
        affPointEquiv N ℤ_[2] ((endoPointOverStep (padicIntEndo 2 N g))^[i.1]
          (padicIntPoint 2 N (zeroSection (Fin N) (Spec (.of ℤ)))))))
    (htriv_s : ∀ v : @IsLocalRing.CotangentSpace _ _ hloc,
      (@localCotangentMap _ _ _ hloc _ hloc
        (restrictCyclicPerm _ hpres : _ →+* _) inferInstance)^[2 ^ s] v = v) :
    j ≤ s + 1 := by
  let pts : Fin (2 ^ j) → (Fin N → ℤ_[2]) := fun i ↦
    affPointEquiv N ℤ_[2] ((endoPointOverStep (padicIntEndo 2 N g))^[i.1]
      (padicIntPoint 2 N (zeroSection (Fin N) (Spec (.of ℤ)))))
  refine suborbit_subalgebra_bound (N := N) hsj pts (orbit_pts_injective g hper)
    (affEndoEquiv N ℤ_[2] (padicIntEndo 2 N (iterateEndo g (2 ^ s)))) ?_ ?_ hloc hpres htriv_s
  · intro k
    let g₂ := padicIntEndo 2 N g
    let g₂s := padicIntEndo 2 N (iterateEndo g (2 ^ s))
    let P₂ := padicIntPoint 2 N (zeroSection (Fin N) (Spec (.of ℤ)))
    have hmod_pt : ∀ m : ℕ, (endoPointOverStep g₂)^[m % 2 ^ j] P₂ =
        (endoPointOverStep g₂)^[m] P₂ := by
      intro m
      have hper_def : primitivePeriod (endoPointOverStep g₂) P₂ = 2 ^ j := by
        rw [primitivePeriod_padicInt_eq]; exact hper
      rw [← hper_def, primitivePeriod_def, Function.iterate_mod_minimalPeriod_eq]
    dsimp only [pts]
    change affPointEquiv N ℤ_[2] ((endoPointOverStep g₂)^[(2 ^ s * k.1 + 2 ^ s) % 2 ^ j] P₂) =
      fun c ↦ MvPolynomial.eval
        (affPointEquiv N ℤ_[2] ((endoPointOverStep g₂)^[2 ^ s * k.1] P₂))
        (affEndoEquiv N ℤ_[2] g₂s c)
    rw [hmod_pt, add_comm (2 ^ s * k.1) (2 ^ s), Function.iterate_add_apply]
    have hiter_endo :
        (endoPointOverStep (S := Spec (.of ℤ_[2])) g₂)^[2 ^ s] =
          endoPointOverStep (S := Spec (.of ℤ_[2])) g₂s := by
      refine funext fun Q ↦ Subtype.ext ?_
      dsimp only [g₂, g₂s]
      rw [iterate_endoPointOverStep_coe, padicIntEndo_iterateEndo]
      rfl
    rw [hiter_endo, affPointEquiv_endoPointOverStep]
  · intro k c
    obtain ⟨q, hq⟩ := dvd_intPointEquiv_zeroSection_iterateEndo g
      (fun c' ↦ by rw [pow_one]; exact hmod c') (2 ^ s * k.1) c
    rw [pow_one] at hq
    have h1 := iterate_endoPointOverStep_coe (padicIntEndo 2 N g)
      (padicIntPoint 2 N (zeroSection (Fin N) (Spec (.of ℤ)))) (2 ^ s * k.1)
    have h2 := congrArg Subtype.val (padicIntEndo_iterateEndo (p := 2) g (2 ^ s * k.1))
    have h3 := congrArg Subtype.val (padicIntPoint_comp (p := 2)
      (zeroSection (Fin N) (Spec (.of ℤ))) (iterateEndo g (2 ^ s * k.1)))
    dsimp only at h1 h2 h3
    have hpt_eq : (endoPointOverStep (padicIntEndo 2 N g))^[2 ^ s * k.1]
        (padicIntPoint 2 N (zeroSection (Fin N) (Spec (.of ℤ)))) =
        padicIntPoint 2 N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ iterateEndo g (2 ^ s * k.1)) :=
      Subtype.ext (by rw [h1, ← h2, ← h3])
    dsimp only [pts]
    change (2 : ℤ_[2]) ∣ affPointEquiv N ℤ_[2] _ c
    rw [hpt_eq, affPointEquiv_padicIntPoint]
    refine ⟨(q : ℤ_[2]), ?_⟩
    dsimp only; rw [hq]; push_cast; ring

/-- If `D̃ ^ r` is idempotent over `ZMod 2` for an odd integer `r`, then any `2 ^ j`-periodic
integral orbit at `0` satisfies `j ≤ 2`. -/
lemma twoAdic_exponent_le_of_idempotent_odd_pow {N j r : ℕ} [NeZero (2 ^ j)]
    (g : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (hper : primitivePeriod (endoPointStep g) (zeroSection (Fin N) (Spec (.of ℤ))) = 2 ^ j)
    (hmod : ∀ c : Fin N, (2 : ℤ) ∣ intPointEquiv N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ g) c)
    (hr : Odd r)
    (hidemp : IsIdempotentElem (((intEndoJacobianAtZero g).map (Int.castRingHom (ZMod 2))) ^ r)) :
    j ≤ 2 := by
  by_cases hj2 : j ≤ 2
  · exact hj2
  have hsj : 1 < j := by omega
  obtain ⟨hloc, hpres, π, hπ_surj, hπ_inter⟩ := orbit_cotangent_intertwine g hper hmod
  let σA := (restrictCyclicPerm _ hpres).toRingHom
  have : IsLocalHom σA := instIsLocalHomRestrictCyclicPerm _ hpres
  let φ := @localCotangentMap _ _ _ hloc _ hloc σA inferInstance
  let u : Fin N → ZMod 2 :=
    fun c ↦ ((intPointEquiv N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ g) c / 2 : ℤ) : ZMod 2)
  let Dtilde : Matrix (Fin N) (Fin N) (ZMod 2) :=
    (intEndoJacobianAtZero g).map (Int.castRingHom (ZMod 2))
  have hφ_pow : ∀ t z, φ^[t] (π z) = π ((cotangentLiftMap u Dtildeᵀ ^ t) z) := by
    intro t
    induction t with
    | zero => intro z; simp
    | succ t iht =>
      intro z
      rw [Function.iterate_succ_apply', iht, pow_succ']
      exact hπ_inter _
  have h3r : ∀ z, φ^[3 * r] (π z) = φ^[r] (π z) := by
    intro z
    rw [hφ_pow, hφ_pow,
      cotangentLiftMap_three_mul_g_eq u Dtildeᵀ (isIdempotentElem_transpose_pow Dtilde hidemp)]
  have hloc_pow : ∀ t : ℕ, IsLocalHom (σA ^ t) := @isLocalHom_pow _ _ σA inferInstance
  have hφ_2j : ∀ v, φ^[2 ^ j] v = v := by
    intro v
    have hmap_pow : ∀ (t : ℕ) (w : @IsLocalRing.CotangentSpace _ _ hloc),
        φ^[t] w = @localCotangentMap _ _ _ hloc _ hloc (σA ^ t) (hloc_pow t) w := by
      intro t
      induction t with
      | zero =>
        intro w
        simp only [Function.iterate_zero_apply]
        refine Eq.trans ?_ (@cotangentSpace_map_congr _ _ _ hloc _ hloc
          (RingHom.id _) (σA ^ 0) (pow_zero σA).symm
          inferInstance (hloc_pow 0) w)
        rw [@localCotangentMap_id _ _ hloc]; rfl
      | succ t iht =>
        intro w
        have hcomp := @localCotangentMap_comp _ _ _ _ hloc _ hloc _ hloc
          (σA ^ t) σA (hloc_pow t) inferInstance
        rw [Function.iterate_succ_apply', iht, ← LinearMap.comp_apply, ← hcomp]
        exact @cotangentSpace_map_congr _ _ _ hloc _ hloc
          (σA.comp (σA ^ t)) (σA ^ (t + 1)) (pow_succ' σA t).symm
          (@RingHom.isLocalHom_comp _ _ _ _ _ _ _ _ inferInstance (hloc_pow t))
          (hloc_pow (t + 1)) w
    have hσ_2j : σA ^ (2 ^ j) = RingHom.id _ := by
      refine RingHom.ext fun a ↦ Subtype.ext (funext fun i ↦ ?_)
      have hσA : ∀ y : _, (σA y).1 = fun m ↦ y.1 (m + 1) := fun _ ↦ rfl
      have hshift : ∀ (t : ℕ) (x : _),
          ((σA ^ t) x).1 = fun idx : Fin (2 ^ j) ↦
            x.1 (idx + ⟨t % 2 ^ j, Nat.mod_lt t (Nat.two_pow_pos j)⟩) := by
        intro t
        induction t with
        | zero =>
          intro x; ext idx
          have hz : (⟨0 % 2 ^ j, Nat.mod_lt 0 (Nat.two_pow_pos j)⟩ : Fin (2 ^ j)) = 0 :=
            Fin.ext (Nat.zero_mod _)
          have h1x : (1 : _ →+* _) x = x := rfl
          rw [pow_zero, h1x, hz, add_zero]
        | succ t iht =>
          intro x
          rw [pow_succ']
          refine funext fun idx ↦ ?_
          have hmulx : (σA * σA ^ t) x = σA ((σA ^ t) x) := rfl
          rw [hmulx, hσA, iht]
          dsimp only
          refine congrArg x.1 (Fin.ext ?_)
          have h1 : (1 : Fin (2 ^ j)).1 = 1 % 2 ^ j := Fin.val_one' _
          simp only [Fin.val_add, h1, Nat.add_mod_mod, Nat.mod_add_mod]
          rw [Nat.add_assoc, Nat.add_comm 1 t]
      rw [hshift (2 ^ j) a]
      dsimp only [RingHom.id_apply]
      have hmod0 : (⟨(2 ^ j) % 2 ^ j, Nat.mod_lt (2 ^ j) (Nat.two_pow_pos j)⟩ : Fin (2 ^ j)) = 0 :=
        Fin.ext (Nat.mod_self _)
      rw [hmod0, add_zero]
    rw [hmap_pow]
    refine (@cotangentSpace_map_congr _ _ _ hloc _ hloc (σA ^ (2 ^ j)) (RingHom.id _) hσ_2j
      (hloc_pow (2 ^ j)) inferInstance v).trans ?_
    rw [@localCotangentMap_id _ _ hloc]; rfl
  have hφ_inj : Function.Injective φ := by
    intro v₁ v₂ h
    have hiter := congrArg (φ^[2 ^ j - 1]) h
    rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply, Nat.succ_eq_add_one,
      Nat.sub_add_cancel (Nat.two_pow_pos j), hφ_2j, hφ_2j] at hiter
    exact hiter
  have hφ_2r : ∀ v, φ^[2 * r] v = v := by
    intro v
    obtain ⟨z, rfl⟩ := hπ_surj v
    apply hφ_inj.iterate r
    rw [← Function.iterate_add_apply, show r + 2 * r = 3 * r by omega, h3r]
  have hcop : Nat.Coprime r (2 ^ (j - 1)) :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr (by obtain ⟨kr, rfl⟩ := hr; omega)).symm).pow_right
      (j - 1)
  have hgt1 : 1 < 2 ^ (j - 1) := Nat.one_lt_two_pow (by omega)
  let c : ℕ := ((ZMod.unitOfCoprime r hcop)⁻¹ : (ZMod (2 ^ (j - 1)))ˣ).val.val
  have hc_zmod : ((r * c : ℕ) : ZMod (2 ^ (j - 1))) = (1 : ZMod (2 ^ (j - 1))) := by
    rw [Nat.cast_mul, ← ZMod.coe_unitOfCoprime r hcop, ZMod.natCast_zmod_val,
      ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hc_mod : (r * c) % 2 ^ (j - 1) = 1 := by
    have h1 := (ZMod.natCast_eq_natCast_iff (r * c) 1 (2 ^ (j - 1))).mp
      (hc_zmod.trans Nat.cast_one.symm)
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hgt1] at h1
  let q : ℕ := r * c / 2 ^ (j - 1)
  have hrc : r * c = 1 + 2 ^ (j - 1) * q := by
    have hdm := Nat.div_add_mod (r * c) (2 ^ (j - 1))
    dsimp only [q]
    omega
  have h2rc : (2 * r) * c = 2 ^ 1 + 2 ^ j * q := by
    have hpow : 2 * 2 ^ (j - 1) = 2 ^ j := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    calc (2 * r) * c = 2 * (r * c) := by ring
      _ = 2 + (2 * 2 ^ (j - 1)) * q := by rw [hrc]; ring
      _ = 2 ^ 1 + 2 ^ j * q := by rw [hpow, pow_one]
  have htriv_1 : ∀ v, φ^[2 ^ 1] v = v := by
    intro v
    have hc_id : (φ^[2 * r])^[c] v = v := Function.IsFixedPt.iterate (hφ_2r v) c
    rw [← Function.iterate_mul, h2rc, Function.iterate_add_apply, Function.iterate_mul,
      Function.IsFixedPt.iterate (hφ_2j v) q] at hc_id
    exact hc_id
  exact fakhruddin_suborbit_bound hsj g hper hmod hloc hpres htriv_1

/-- If `D̃ ^ 4 = 1` and `1 + D̃ + D̃ ^ 2 + D̃ ^ 3 = 0` over `ZMod 2`, then `j ≤ 3`. -/
lemma twoAdic_exponent_le_of_geom_zero_four {N j : ℕ} [NeZero (2 ^ j)]
    (g : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (hper : primitivePeriod (endoPointStep g) (zeroSection (Fin N) (Spec (.of ℤ))) = 2 ^ j)
    (hmod : ∀ c : Fin N, (2 : ℤ) ∣ intPointEquiv N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ g) c)
    (hD4 : ((intEndoJacobianAtZero g).map (Int.castRingHom (ZMod 2))) ^ 4 = 1)
    (hgeom : ∑ s ∈ Finset.range 4,
      ((intEndoJacobianAtZero g).map (Int.castRingHom (ZMod 2))) ^ s = 0) :
    j ≤ 3 := by
  by_cases hj3 : j ≤ 3
  · exact hj3
  have hsj : 2 < j := by omega
  obtain ⟨hloc, hpres, π, hπ_surj, hπ_inter⟩ := orbit_cotangent_intertwine g hper hmod
  let σA := (restrictCyclicPerm _ hpres).toRingHom
  have : IsLocalHom σA := instIsLocalHomRestrictCyclicPerm _ hpres
  let φ := @localCotangentMap _ _ _ hloc _ hloc σA inferInstance
  let u : Fin N → ZMod 2 :=
    fun c ↦ ((intPointEquiv N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ g) c / 2 : ℤ) : ZMod 2)
  let Dtilde : Matrix (Fin N) (Fin N) (ZMod 2) :=
    (intEndoJacobianAtZero g).map (Int.castRingHom (ZMod 2))
  have hD4T : (Dtildeᵀ) ^ 4 = 1 := by
    rw [← Matrix.transpose_pow, hD4, Matrix.transpose_one]
  have hgeomT : ∑ s ∈ Finset.range 4, (Dtildeᵀ) ^ s = 0 := by
    simp_rw [← Matrix.transpose_pow]
    rw [← Matrix.transpose_sum, hgeom, Matrix.transpose_zero]
  have hφ_pow : ∀ t z, φ^[t] (π z) = π ((cotangentLiftMap u Dtildeᵀ ^ t) z) := by
    intro t
    induction t with
    | zero => intro z; simp
    | succ t iht =>
      intro z
      rw [Function.iterate_succ_apply', iht, pow_succ']
      exact hπ_inter _
  have htriv_2 : ∀ v, φ^[2 ^ 2] v = v := by
    intro v
    obtain ⟨z, rfl⟩ := hπ_surj v
    change φ^[4] (π z) = π z
    rw [hφ_pow, cotangentLiftMap_pow_eq_one_of_geom_zero u Dtildeᵀ hD4T hgeomT]
    simp
  exact fakhruddin_suborbit_bound hsj g hper hmod hloc hpres htriv_2

end SuborbitRestriction

section ValuationBound

/-- At `N = 3` and `p = 2`, if `matrixOrderG D̃ = 4`, then `D̃ ^ 4 = 1` and
`1 + D̃ + D̃ ^ 2 + D̃ ^ 3 = 0` over `ZMod 2`. -/
lemma matrixOrderG_two_pow_three_geom_zero
    (g : 𝔸(Fin 3; Spec (.of ℤ)) ⟶ 𝔸(Fin 3; Spec (.of ℤ)))
    (hgord :
      matrixOrderG (by decide : 0 < 3)
        ((intEndoJacobianAtZero g).map (Int.castRingHom (ZMod 2))) = 4) :
    let Dtilde := (intEndoJacobianAtZero g).map (Int.castRingHom (ZMod 2))
    Dtilde ^ 4 = 1 ∧ ∑ s ∈ Finset.range 4, Dtilde ^ s = 0 := by
  intro Dtilde
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hid4 : IsIdempotentElem (Dtilde ^ 4) := by
    rw [← hgord]; exact isIdempotentElem_pow_matrixOrderG (by decide : 0 < 3) Dtilde
  have hnot1 : ¬ IsIdempotentElem (Dtilde ^ 1) := fun h ↦ by
    have := matrixOrderG_min (by decide : 0 < 3) Dtilde (by decide)
      ((isDiagZeroOne_iff_isIdempotentElem _).mpr h)
    rw [hgord] at this; omega
  have hnot2 : ¬ IsIdempotentElem (Dtilde ^ 2) := fun h ↦ by
    have := matrixOrderG_min (by decide : 0 < 3) Dtilde (by decide)
      ((isDiagZeroOne_iff_isIdempotentElem _).mpr h)
    rw [hgord] at this; omega
  have hnot3 : ¬ IsIdempotentElem (Dtilde ^ 3) := fun h ↦ by
    have := matrixOrderG_min (by decide : 0 < 3) Dtilde (by decide)
      ((isDiagZeroOne_iff_isIdempotentElem _).mpr h)
    rw [hgord] at this; omega
  have hch := Matrix.aeval_self_charpoly Dtilde
  have hdeg : Dtilde.charpoly.natDegree = 3 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hmonic : Dtilde.charpoly.Monic := Matrix.charpoly_monic Dtilde
  let c₀ : ZMod 2 := Dtilde.charpoly.coeff 0
  let c₁ : ZMod 2 := Dtilde.charpoly.coeff 1
  let c₂ : ZMod 2 := Dtilde.charpoly.coeff 2
  have hpoly_eq : Dtilde.charpoly =
      Polynomial.X ^ 3 + Polynomial.C c₂ * Polynomial.X ^ 2 +
        Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀ := by
    ext k
    rcases k with _ | _ | _ | _ | k
    · simp [c₀]
    · simp [c₁]
    · simp [c₂]
    · have hc3 : Dtilde.charpoly.coeff 3 = 1 := by
        have hlc : Dtilde.charpoly.coeff Dtilde.charpoly.natDegree = 1 := hmonic.leadingCoeff
        rwa [hdeg] at hlc
      simp [hc3]
    · have hk_gt : Dtilde.charpoly.natDegree < k + 4 := by omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hk_gt, Polynomial.coeff_X_pow]
  rw [hpoly_eq] at hch
  simp only [map_add, map_mul, Polynomial.aeval_X_pow, Polynomial.aeval_X,
    Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one] at hch
  have h2 : ∀ M : Matrix (Fin 3) (Fin 3) (ZMod 2), M + M = 0 := fun M ↦ by
    ext i j; exact CharTwo.add_self_eq_zero (M i j)
  have h2mul :
      ∀ M : Matrix (Fin 3) (Fin 3) (ZMod 2), (2 : Matrix (Fin 3) (Fin 3) (ZMod 2)) * M = 0 :=
    fun M ↦ by rw [two_mul, h2]
  have hD3 : Dtilde ^ 3 =
      c₂ • Dtilde ^ 2 + c₁ • Dtilde + c₀ • (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) := by
    have hch' : Dtilde ^ 3 + (c₂ • Dtilde ^ 2 + c₁ • Dtilde + c₀ • 1) = 0 := by
      simpa [mul_one, add_assoc] using hch
    calc Dtilde ^ 3 = Dtilde ^ 3 + (c₂ • Dtilde ^ 2 + c₁ • Dtilde + c₀ • 1) +
          (c₂ • Dtilde ^ 2 + c₁ • Dtilde + c₀ • 1) := by
          rw [add_assoc (Dtilde ^ 3), h2, add_zero]
      _ = c₂ • Dtilde ^ 2 + c₁ • Dtilde + c₀ • 1 := by rw [hch', zero_add]
  have hD8 : Dtilde ^ 8 = Dtilde ^ 4 := by
    rw [show 8 = 4 + 4 by decide, pow_add]; exact hid4.eq
  have h2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> [left; right] <;> rfl
  rcases h2_cases c₀ with hc₀ | hc₀ <;>
    rcases h2_cases c₁ with hc₁ | hc₁ <;>
    rcases h2_cases c₂ with hc₂ | hc₂
  · exfalso; apply hnot3
    change Dtilde ^ 3 * Dtilde ^ 3 = Dtilde ^ 3
    simp [hD3, hc₀, hc₁, hc₂]
  · exfalso; apply hnot2
    change Dtilde ^ 2 * Dtilde ^ 2 = Dtilde ^ 2
    have hD3' : Dtilde ^ 3 = Dtilde ^ 2 := by simpa [hc₀, hc₁, hc₂] using hD3
    calc Dtilde ^ 2 * Dtilde ^ 2 = Dtilde ^ 3 * Dtilde := by
          rw [← pow_add, show 2 + 2 = 3 + 1 by decide, pow_succ]
      _ = Dtilde ^ 2 * Dtilde := by rw [hD3']
      _ = Dtilde ^ 3 := (pow_succ Dtilde 2).symm
      _ = Dtilde ^ 2 := hD3'
  · exfalso; apply hnot2
    change Dtilde ^ 2 * Dtilde ^ 2 = Dtilde ^ 2
    have hD3' : Dtilde ^ 3 = Dtilde := by simpa [hc₀, hc₁, hc₂] using hD3
    calc Dtilde ^ 2 * Dtilde ^ 2 = Dtilde ^ 3 * Dtilde := by
          rw [← pow_add, show 2 + 2 = 3 + 1 by decide, pow_succ]
      _ = Dtilde * Dtilde := by rw [hD3']
      _ = Dtilde ^ 2 := (sq Dtilde).symm
  · exfalso; apply hnot3
    change Dtilde ^ 3 * Dtilde ^ 3 = Dtilde ^ 3
    have hD3' : Dtilde ^ 3 = Dtilde ^ 2 + Dtilde := by simpa [hc₀, hc₁, hc₂] using hD3
    have hD4' : Dtilde ^ 4 = Dtilde := by
      calc Dtilde ^ 4 = Dtilde ^ 3 * Dtilde := pow_succ Dtilde 3
        _ = (Dtilde ^ 2 + Dtilde) * Dtilde := by rw [hD3']
        _ = Dtilde ^ 3 + Dtilde ^ 2 := by rw [add_mul, ← pow_succ, ← sq]
        _ = (Dtilde ^ 2 + Dtilde) + Dtilde ^ 2 := by rw [hD3']
        _ = Dtilde := by abel_nf; simp [h2mul]
    calc Dtilde ^ 3 * Dtilde ^ 3 = Dtilde ^ 4 * Dtilde ^ 2 := by rw [← pow_add, ← pow_add]
      _ = Dtilde * Dtilde ^ 2 := by rw [hD4']
      _ = Dtilde ^ 3 := by rw [← pow_succ']
  · exfalso; apply hnot3
    change Dtilde ^ 3 * Dtilde ^ 3 = Dtilde ^ 3
    have hD3' : Dtilde ^ 3 = 1 := by simpa [hc₀, hc₁, hc₂] using hD3
    rw [hD3', mul_one]
  · exfalso
    have hD3' : Dtilde ^ 3 = Dtilde ^ 2 + 1 := by simpa [hc₀, hc₁, hc₂] using hD3
    have hD4' : Dtilde ^ 4 = Dtilde ^ 2 + Dtilde + 1 := by
      calc Dtilde ^ 4 = Dtilde ^ 3 * Dtilde := pow_succ Dtilde 3
        _ = (Dtilde ^ 2 + 1) * Dtilde := by rw [hD3']
        _ = Dtilde ^ 3 + Dtilde := by rw [add_mul, one_mul, ← pow_succ]
        _ = Dtilde ^ 2 + Dtilde + 1 := by rw [hD3']; abel
    have hD7' : Dtilde ^ 7 = 1 := by
      calc Dtilde ^ 7 = Dtilde ^ 4 * Dtilde ^ 3 := by rw [← pow_add]
        _ = (Dtilde ^ 2 + Dtilde + 1) * (Dtilde ^ 2 + 1) := by rw [hD4', hD3']
        _ = Dtilde ^ 4 + Dtilde ^ 3 + Dtilde ^ 2 + Dtilde ^ 2 + Dtilde + 1 := by
            noncomm_ring
        _ = (Dtilde ^ 2 + Dtilde + 1) + (Dtilde ^ 2 + 1) +
              Dtilde ^ 2 + Dtilde ^ 2 + Dtilde + 1 := by
            rw [hD4', hD3']
        _ = 1 := by
            simp only [add_assoc, add_left_comm, add_comm, h2, zero_add]
    have hD8' : Dtilde ^ 8 = Dtilde := by
      rw [show 8 = 7 + 1 by decide, pow_add, hD7', one_mul, pow_one]
    have hDeq : Dtilde ^ 2 + 1 = 0 := by
      have h1 : Dtilde ^ 4 = Dtilde := by rw [← hD8, hD8']
      rw [hD4'] at h1
      calc Dtilde ^ 2 + 1 = (Dtilde ^ 2 + Dtilde + 1) + Dtilde := by abel_nf; simp [h2mul]
        _ = Dtilde + Dtilde := by rw [h1]
        _ = 0 := h2 Dtilde
    apply hnot2
    change Dtilde ^ 2 * Dtilde ^ 2 = Dtilde ^ 2
    have hD2_1 : Dtilde ^ 2 = 1 := by
      calc Dtilde ^ 2 = (Dtilde ^ 2 + 1) + 1 := by rw [add_assoc, h2 1, add_zero]
        _ = 1 := by rw [hDeq, zero_add]
    rw [hD2_1, mul_one]
  · exfalso
    have hD3' : Dtilde ^ 3 = Dtilde + 1 := by simpa [hc₀, hc₁, hc₂] using hD3
    have hD4' : Dtilde ^ 4 = Dtilde ^ 2 + Dtilde := by
      calc Dtilde ^ 4 = Dtilde ^ 3 * Dtilde := pow_succ Dtilde 3
        _ = (Dtilde + 1) * Dtilde := by rw [hD3']
        _ = Dtilde ^ 2 + Dtilde := by rw [add_mul, one_mul, sq]
    have hD7' : Dtilde ^ 7 = 1 := by
      calc Dtilde ^ 7 = Dtilde ^ 4 * Dtilde ^ 3 := by rw [← pow_add]
        _ = (Dtilde ^ 2 + Dtilde) * (Dtilde + 1) := by rw [hD4', hD3']
        _ = Dtilde ^ 3 + Dtilde := by noncomm_ring; simp [h2mul]
        _ = (Dtilde + 1) + Dtilde := by rw [hD3']
        _ = 1 := by abel_nf; simp [h2mul]
    have hD8' : Dtilde ^ 8 = Dtilde := by
      rw [show 8 = 7 + 1 by decide, pow_add, hD7', one_mul, pow_one]
    have hDeq : Dtilde ^ 2 = 0 := by
      have h1 : Dtilde ^ 4 = Dtilde := by rw [← hD8, hD8']
      rw [hD4'] at h1
      calc Dtilde ^ 2 = (Dtilde ^ 2 + Dtilde) + Dtilde := by abel_nf; simp [h2mul]
        _ = Dtilde + Dtilde := by rw [h1]
        _ = 0 := h2 Dtilde
    apply hnot2
    change Dtilde ^ 2 * Dtilde ^ 2 = Dtilde ^ 2
    rw [hDeq, mul_zero]
  · have hD3' : Dtilde ^ 3 = Dtilde ^ 2 + Dtilde + 1 := by simpa [hc₀, hc₁, hc₂] using hD3
    have hgeom' : ∑ s ∈ Finset.range 4, Dtilde ^ s = 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one, pow_zero, pow_one, hD3']
      simp only [add_assoc, add_comm, h2]
    refine ⟨?_, hgeom'⟩
    calc Dtilde ^ 4 = Dtilde ^ 3 * Dtilde := pow_succ Dtilde 3
      _ = (Dtilde ^ 2 + Dtilde + 1) * Dtilde := by rw [hD3']
      _ = Dtilde ^ 3 + Dtilde ^ 2 + Dtilde := by rw [add_mul, add_mul, one_mul, ← pow_succ, ← sq]
      _ = (Dtilde ^ 2 + Dtilde + 1) + Dtilde ^ 2 + Dtilde := by rw [hD3']
      _ = 1 := by abel_nf; simp [h2mul]

private lemma endoPointStep_iterateEndo_spec {N : ℕ}
    (g : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ))) (k : ℕ)
    (Q : Spec (.of ℤ) ⟶ 𝔸(Fin N; Spec (.of ℤ))) :
    endoPointStep (iterateEndo g k) Q = (endoPointStep g)^[k] Q := by
  rw [endoPointStep_def, iterate_endoPointStep]

/-- For `N ≥ 2` and an endomorphism `g` fixing `0 mod 2` whose periodic orbit at `0` has primitive
period `d * 2 ^ e` with `d ∣ matrixOrderG hN D̃`:
1. `multiplicity 2 d + e ≤ multiplicity 2 (matrixOrderG hN D̃) + 2`.
2. `multiplicity 2 d + e ≤ N` unconditionally for all `N ≥ 2`. -/
lemma twoAdic_exponent_le_of_fixed_mod_two {N d e : ℕ} (hN : 2 ≤ N)
    (g : 𝔸(Fin N; Spec (.of ℤ)) ⟶ 𝔸(Fin N; Spec (.of ℤ)))
    (hg_zero : reduceModPPoint 2 N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ g) =
      reduceModPPoint 2 N (zeroSection (Fin N) (Spec (.of ℤ))))
    (hper : primitivePeriod (endoPointStep g) (zeroSection (Fin N) (Spec (.of ℤ))) = d * 2 ^ e)
    (hd_dvd :
      d ∣ matrixOrderG (by omega : 0 < N)
        ((intEndoJacobianAtZero g).map (Int.castRingHom (ZMod 2)))) :
    let Dtilde := (intEndoJacobianAtZero g).map (Int.castRingHom (ZMod 2))
    multiplicity 2 d + e ≤ multiplicity 2 (matrixOrderG (by omega : 0 < N) Dtilde) + 2 ∧
      multiplicity 2 d + e ≤ N := by
  intro D₀
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hN1 : 0 < N := by omega
  set g_ord := matrixOrderG hN1 D₀
  have hgord_pos : 0 < g_ord := matrixOrderG_pos hN1 D₀
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hgord_pos
  set e₀ := multiplicity 2 g_ord
  set e_d := multiplicity 2 d
  set j := e + e_d
  have he_d_le : e_d ≤ e₀ :=
    (multiplicity_dvd_iff_le (Nat.ne_of_gt hgord_pos)).mp ((pow_multiplicity_dvd 2 d).trans hd_dvd)
  have hord_dvd_d : 2 ^ e_d ∣ d := pow_multiplicity_dvd 2 d
  obtain ⟨d₁, hd₁_eq⟩ := hord_dvd_d
  have hd₁_pos : 0 < d₁ := by
    by_contra h0; push Not at h0; simp [Nat.le_zero.mp h0] at hd₁_eq; omega
  have hd₁_odd : Odd d₁ := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro h2
    have hpow : 2 ^ (e_d + 1) ∣ d := by
      rcases h2 with ⟨k, rfl⟩
      exact ⟨k, by rw [hd₁_eq, pow_succ]; ring⟩
    have hle := (multiplicity_dvd_iff_le (Nat.ne_of_gt hd_pos)).mp hpow
    omega
  have hord_dvd_g : 2 ^ e₀ ∣ g_ord := pow_multiplicity_dvd 2 g_ord
  obtain ⟨r, hr_eq⟩ := hord_dvd_g
  have hr_pos : 0 < r := by
    by_contra h0; push Not at h0; simp [Nat.le_zero.mp h0] at hr_eq; omega
  have hr_odd : Odd r := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro h2
    have hpow : 2 ^ (e₀ + 1) ∣ g_ord := by
      rcases h2 with ⟨k, rfl⟩
      exact ⟨k, by rw [hr_eq, pow_succ]; ring⟩
    have hle := (multiplicity_dvd_iff_le (Nat.ne_of_gt hgord_pos)).mp hpow
    omega
  have hP0_per : IsPeriodicPoint (endoPointStep g) (zeroSection (Fin N) (Spec (.of ℤ))) := by
    rw [← primitivePeriod_pos_iff, hper]
    exact Nat.mul_pos hd_pos (Nat.two_pow_pos e)
  let g₁ := iterateEndo g d₁
  have hg₁_per :
      primitivePeriod (endoPointStep g₁) (zeroSection (Fin N) (Spec (.of ℤ))) = 2 ^ j := by
    dsimp only [g₁]
    have hstep_eq : endoPointStep (iterateEndo g d₁) = (endoPointStep g)^[d₁] :=
      funext fun Q ↦ endoPointStep_iterateEndo_spec g d₁ Q
    rw [hstep_eq,
      primitivePeriod_iterate_of_dvd hP0_per ⟨2 ^ e_d * 2 ^ e, by rw [hper, hd₁_eq]; ring⟩,
      hper, hd₁_eq, show 2 ^ e_d * d₁ * 2 ^ e = d₁ * 2 ^ j by dsimp only [j]; rw [pow_add]; ring,
      Nat.mul_div_cancel_left _ hd₁_pos]
  have hg_mod_g :
      ∀ c : Fin N, (2 : ℤ) ∣ intPointEquiv N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ g) c := by
    intro c
    have h0 := congrArg (fun Q ↦ affPointEquiv N (ZMod 2) Q c) hg_zero
    rw [affPointEquiv_reduceModPPoint, affPointEquiv_reduceModPPoint] at h0
    dsimp only at h0
    rw [intPointEquiv_zeroSection, Pi.zero_apply, Int.cast_zero] at h0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0
  have hg₁_mod :
      ∀ c : Fin N, (2 : ℤ) ∣ intPointEquiv N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ g₁) c := by
    intro c
    have hfix : ∀ t, reduceModPPoint 2 N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ iterateEndo g t) =
        reduceModPPoint 2 N (zeroSection (Fin N) (Spec (.of ℤ))) := by
      intro t
      induction t with
      | zero => simp [iterateEndo_zero]
      | succ t iht =>
        rw [iterateEndo_succ, ← Category.assoc]
        have hcomp :
            reduceModPPoint 2 N ((zeroSection (Fin N) (Spec (.of ℤ)) ≫ iterateEndo g t) ≫ g) =
              reduceModPPoint 2 N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ g) := by
          rw [reduceModPPoint_comp]; symm; rw [reduceModPPoint_comp]; symm; congr 1
          rw [iht]
        exact hcomp.trans hg_zero
    have h0 := congrArg (fun Q ↦ affPointEquiv N (ZMod 2) Q c) (hfix d₁)
    rw [affPointEquiv_reduceModPPoint, affPointEquiv_reduceModPPoint] at h0
    dsimp only at h0
    rw [intPointEquiv_zeroSection, Pi.zero_apply, Int.cast_zero] at h0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0
  have hj_le_e0_2 : j ≤ e₀ + 2 := by
    by_cases hje0 : j ≤ e₀
    · omega
    have hgt_e0 : e₀ < j := by omega
    let g₂ := iterateEndo g₁ (2 ^ e₀)
    have hP0_per1 : IsPeriodicPoint (endoPointStep g₁) (zeroSection (Fin N) (Spec (.of ℤ))) := by
      rw [← primitivePeriod_pos_iff, hg₁_per]; exact Nat.two_pow_pos j
    have hg₂_per : primitivePeriod (endoPointStep g₂) (zeroSection (Fin N) (Spec (.of ℤ))) =
        2 ^ (j - e₀) := by
      dsimp only [g₂]
      have hdvd_2 : 2 ^ e₀ ∣ 2 ^ j := Nat.pow_dvd_pow 2 (le_of_lt hgt_e0)
      have hstep_eq : endoPointStep (iterateEndo g₁ (2 ^ e₀)) = (endoPointStep g₁)^[2 ^ e₀] :=
        funext fun Q ↦ endoPointStep_iterateEndo_spec g₁ (2 ^ e₀) Q
      rw [hstep_eq,
        primitivePeriod_iterate_of_dvd hP0_per1 (hg₁_per ▸ hdvd_2), hg₁_per,
        Nat.pow_div (le_of_lt hgt_e0) (by decide : 0 < 2)]
    have hg₁_zero : reduceModPPoint 2 N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ g₁) =
        reduceModPPoint 2 N (zeroSection (Fin N) (Spec (.of ℤ))) := by
      apply (affPointEquiv N (ZMod 2)).injective
      ext c'
      rw [affPointEquiv_reduceModPPoint, affPointEquiv_reduceModPPoint]
      dsimp only
      rw [intPointEquiv_zeroSection, Pi.zero_apply, Int.cast_zero]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (hg₁_mod c')
    have hg₂_mod :
        ∀ c : Fin N, (2 : ℤ) ∣ intPointEquiv N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ g₂) c := by
      intro c
      have hfix : ∀ t, reduceModPPoint 2 N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ iterateEndo g₁ t) =
          reduceModPPoint 2 N (zeroSection (Fin N) (Spec (.of ℤ))) := by
        intro t
        induction t with
        | zero => simp [iterateEndo_zero]
        | succ t iht =>
          rw [iterateEndo_succ, ← Category.assoc]
          have hcomp :
              reduceModPPoint 2 N
                  ((zeroSection (Fin N) (Spec (.of ℤ)) ≫ iterateEndo g₁ t) ≫ g₁) =
                reduceModPPoint 2 N (zeroSection (Fin N) (Spec (.of ℤ)) ≫ g₁) := by
            rw [reduceModPPoint_comp]; symm; rw [reduceModPPoint_comp]; symm; congr 1
            rw [iht]
          exact hcomp.trans hg₁_zero
      have h0 := congrArg (fun Q ↦ affPointEquiv N (ZMod 2) Q c) (hfix (2 ^ e₀))
      rw [affPointEquiv_reduceModPPoint, affPointEquiv_reduceModPPoint] at h0
      dsimp only at h0
      rw [intPointEquiv_zeroSection, Pi.zero_apply, Int.cast_zero] at h0
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0
    have hD₂ : ((intEndoJacobianAtZero g₂).map (Int.castRingHom (ZMod 2))) =
        D₀ ^ (d₁ * 2 ^ e₀) := by
      have h1 := intEndoJacobianAtZero_iterateEndo_map_zmod (p := 2) g hg_mod_g d₁
      have h2 := intEndoJacobianAtZero_iterateEndo_map_zmod (p := 2) g₁ hg₁_mod (2 ^ e₀)
      dsimp only [g₂, g₁, D₀] at h1 h2 ⊢
      rw [h2, h1, ← pow_mul]
    have hidemp_r : IsIdempotentElem
        (((intEndoJacobianAtZero g₂).map (Int.castRingHom (ZMod 2))) ^ r) := by
      rw [hD₂, ← pow_mul, show d₁ * 2 ^ e₀ * r = (2 ^ e₀ * r) * d₁ by ring, ← hr_eq, pow_mul]
      exact (isIdempotentElem_pow_matrixOrderG hN1 D₀).pow d₁
    have hsub := twoAdic_exponent_le_of_idempotent_odd_pow g₂ hg₂_per hg₂_mod hr_odd hidemp_r
    omega
  have he0_le : e₀ ≤ N - 1 := by
    have hgord_lt : g_ord < 2 ^ N := by
      have := matrixOrderG_le hN1 D₀
      have : 1 ≤ 2 ^ N := Nat.one_le_two_pow
      omega
    have hpow_le : 2 ^ e₀ ≤ g_ord := by
      rw [hr_eq]; exact Nat.le_mul_of_pos_right _ hr_pos
    have hpow_lt : 2 ^ e₀ < 2 ^ N := lt_of_le_of_lt hpow_le hgord_lt
    have he0_lt : e₀ < N := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt
    omega
  have hsum_eq : e_d + e = j := Nat.add_comm e_d e
  have h_ne2 : N ≠ 2 → multiplicity 2 d + e ≤ N := by
    intro hN_ne2
    by_cases he0_small : e₀ ≤ N - 2
    · omega
    have he0_eq : e₀ = N - 1 := by omega
    have hr1 : r = 1 := by
      have hgord_lt : g_ord < 2 ^ N := by
        have := matrixOrderG_le hN1 D₀; have : 1 ≤ 2 ^ N := Nat.one_le_two_pow; omega
      have h2N : 2 ^ N = 2 * 2 ^ (N - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [hr_eq, he0_eq, h2N] at hgord_lt
      have hr_lt2 : r < 2 := by nlinarith [Nat.two_pow_pos (N - 1)]
      omega
    have hgord_eq : g_ord = 2 ^ (N - 1) := by rw [hr_eq, hr1, he0_eq, mul_one]
    have hN3 : N = 3 := by
      by_contra hN_ne3
      have hN4 : 4 ≤ N := by omega
      have hdvd_half : d ∣ 2 ^ (N - 1) := hgord_eq ▸ hd_dvd
      have hd_eq : d = 2 ^ e_d := by
        rw [hd₁_eq]
        have : d₁ = 1 := by
          obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_half
          rw [hd₁_eq] at hk
          have heq_k : e_d = k := by
            by_contra hne
            rcases lt_trichotomy e_d k with hlt | rfl | hgt
            · have h2dvd : 2 ^ (e_d + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 hlt
              rw [← hk, pow_succ] at h2dvd
              have h2d1 : 2 ∣ d₁ :=
                (Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos e_d)).mp h2dvd
              obtain ⟨kd, hkd⟩ := hd₁_odd
              omega
            · exact hne rfl
            · have h2dvd : 2 ^ (k + 1) ∣ 2 ^ e_d := Nat.pow_dvd_pow 2 hgt
              have h2dvd' : 2 ^ (k + 1) ∣ 2 ^ k :=
                h2dvd.trans ((Nat.dvd_mul_right _ d₁).trans (hk ▸ dvd_rfl))
              have hle := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp h2dvd'
              omega
          subst heq_k
          exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos e_d) (hk.trans (mul_one _).symm)
        rw [this, mul_one]
      have hid_half : IsIdempotentElem (D₀ ^ (2 ^ (N - 1))) := by
        rw [← hgord_eq]; exact isIdempotentElem_pow_matrixOrderG hN1 D₀
      have hnot_quarter : ¬ IsIdempotentElem (D₀ ^ (2 ^ (N - 2))) := by
        intro hq
        have hmin := matrixOrderG_min hN1 D₀ (Nat.two_pow_pos (N - 2))
          ((isDiagZeroOne_iff_isIdempotentElem _).mpr hq)
        have hlt : 2 ^ (N - 2) < 2 ^ (N - 1) := Nat.pow_lt_pow_right (by decide) (by omega)
        omega
      exfalso; apply hnot_quarter
      have hpow4 : ∀ k : ℕ, 4 ≤ k → k ≤ 2 ^ (k - 2) := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => decide
        | succ k hk ih =>
          have hsub : k + 1 - 2 = (k - 2) + 1 := by omega
          rw [hsub, pow_succ]
          have : 1 ≤ 2 ^ (k - 2) := Nat.one_le_two_pow
          omega
      have hN_le_pow : N ≤ 2 ^ (N - 2) := hpow4 N hN4
      have hmp_dvd_char : minpoly (ZMod 2) D₀ ∣ D₀.charpoly :=
        minpoly.dvd (ZMod 2) D₀ (Matrix.aeval_self_charpoly D₀)
      have hmp_deg : (minpoly (ZMod 2) D₀).natDegree ≤ N := by
        have hle := Polynomial.natDegree_le_of_dvd hmp_dvd_char (Matrix.charpoly_monic D₀).ne_zero
        rwa [Matrix.charpoly_natDegree_eq_dim D₀, Fintype.card_fin N] at hle
      have hfrob_poly : ∀ k : ℕ, (Polynomial.X - (1 : Polynomial (ZMod 2))) ^ (2 ^ k) =
          Polynomial.X ^ (2 ^ k) - 1 := by
        intro k
        have hP2 : ∀ P : Polynomial (ZMod 2), P + P = 0 := fun P ↦ by
          ext i; rw [Polynomial.coeff_add, Polynomial.coeff_zero]
          exact CharTwo.add_self_eq_zero (P.coeff i)
        have hPneg : ∀ P : Polynomial (ZMod 2), -P = P := fun P ↦ by
          ext i; rw [Polynomial.coeff_neg]; exact CharTwo.neg_eq (P.coeff i)
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, pow_mul, ih, sub_sq, one_pow, ← pow_mul, mul_comm (2 ^ k) 2, two_mul,
            mul_one]
          have hmid : (2 : Polynomial (ZMod 2)) * Polynomial.X ^ (2 ^ k) =
              Polynomial.X ^ (2 ^ k) + Polynomial.X ^ (2 ^ k) := two_mul _
          rw [hmid, hP2, sub_zero, sub_eq_add_neg, hPneg]
      have h2N : D₀ ^ (2 ^ N) = D₀ ^ (2 ^ (N - 1)) := by
        rw [show 2 ^ N = 2 ^ (N - 1) + 2 ^ (N - 1) by
          rw [← two_mul, ← pow_succ', Nat.sub_add_cancel (by omega)], pow_add]
        exact hid_half.eq
      have hmp_dvd_frob : minpoly (ZMod 2) D₀ ∣
          Polynomial.X ^ (2 ^ (N - 1)) * (Polynomial.X - 1) ^ (2 ^ (N - 1)) := by
        refine minpoly.dvd (ZMod 2) D₀ ?_
        rw [hfrob_poly (N - 1), mul_sub, mul_one, ← pow_add,
          show 2 ^ (N - 1) + 2 ^ (N - 1) = 2 ^ N by
            rw [← two_mul, ← pow_succ', Nat.sub_add_cancel (by omega)]]
        simp only [map_sub, map_pow, Polynomial.aeval_X, sub_eq_zero]
        exact h2N
      have hp_dvd_q : minpoly (ZMod 2) D₀ ∣
          Polynomial.X ^ (2 ^ (N - 2)) * (Polynomial.X - 1) ^ (2 ^ (N - 2)) := by
        set p := minpoly (ZMod 2) D₀
        have hp_ne : p ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral D₀)
        have hmonic_one : ∀ q : Polynomial (ZMod 2), q.Monic → q ∣ 1 → q = 1 := by
          intro q hmon hdvd1
          have hdeg0 : q.natDegree = 0 := by
            have hle := Polynomial.natDegree_le_of_dvd hdvd1 one_ne_zero
            rw [Polynomial.natDegree_one] at hle
            exact Nat.eq_zero_of_le_zero hle
          have hlc : q.coeff 0 = 1 := by
            have := hmon.leadingCoeff; rwa [Polynomial.leadingCoeff, hdeg0] at this
          rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hlc, Polynomial.C_1]
        have hp_split : ∃ a b : ℕ, p = Polynomial.X ^ a * (Polynomial.X - 1) ^ b := by
          have hfac : ∀ (d : ℕ) (q : Polynomial (ZMod 2)), q.natDegree = d → q ≠ 0 →
              q ∣ Polynomial.X ^ (2 ^ (N - 1)) * (Polynomial.X - 1) ^ (2 ^ (N - 1)) →
              q.Monic → ∃ a b : ℕ, q = Polynomial.X ^ a * (Polynomial.X - 1) ^ b := by
            intro d
            induction d with
            | zero =>
              intro q hdeg0 _ _ hmon
              refine ⟨0, 0, ?_⟩
              simp only [pow_zero, mul_one]
              have hlc : q.coeff 0 = 1 := by
                have := hmon.leadingCoeff; rwa [Polynomial.leadingCoeff, hdeg0] at this
              rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hlc, Polynomial.C_1]
            | succ d ihd =>
              intro q hdegd hq0 hq hmon
              by_cases hX : Polynomial.X ∣ q
              · obtain ⟨q', rfl⟩ := hX
                have hq'0 : q' ≠ 0 := right_ne_zero_of_mul hq0
                have hq'mon : q'.Monic := Polynomial.monic_X.of_mul_monic_left hmon
                have hdeg' : q'.natDegree = d := by
                  rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hq'0,
                    Polynomial.natDegree_X] at hdegd
                  omega
                obtain ⟨a, b, hab⟩ := ihd q' hdeg' hq'0 ((dvd_mul_left q' _).trans hq) hq'mon
                refine ⟨a + 1, b, ?_⟩
                rw [hab, pow_succ']; ring
              · by_cases hX1 : (Polynomial.X - 1) ∣ q
                · obtain ⟨q', rfl⟩ := hX1
                  have hq'0 : q' ≠ 0 := right_ne_zero_of_mul hq0
                  have hX1_ne : (Polynomial.X - (1 : Polynomial (ZMod 2))) ≠ 0 := by
                    rw [← Polynomial.C_1]; exact Polynomial.X_sub_C_ne_zero 1
                  have hX1_mon : (Polynomial.X - (1 : Polynomial (ZMod 2))).Monic := by
                    rw [← Polynomial.C_1]; exact Polynomial.monic_X_sub_C 1
                  have hq'mon : q'.Monic := hX1_mon.of_mul_monic_left hmon
                  have hdeg' : q'.natDegree = d := by
                    rw [Polynomial.natDegree_mul hX1_ne hq'0, ← Polynomial.C_1,
                      Polynomial.natDegree_X_sub_C] at hdegd
                    omega
                  obtain ⟨a, b, hab⟩ := ihd q' hdeg' hq'0 ((dvd_mul_left q' _).trans hq) hq'mon
                  refine ⟨a, b + 1, ?_⟩
                  rw [hab, pow_succ']; ring
                · have hcop1 : IsCoprime q (Polynomial.X ^ (2 ^ (N - 1))) :=
                    (Polynomial.irreducible_X.coprime_iff_not_dvd.mpr hX).symm.pow_right
                  have hX1_irr : Irreducible (Polynomial.X - (1 : Polynomial (ZMod 2))) := by
                    rw [← Polynomial.C_1]; exact Polynomial.irreducible_X_sub_C 1
                  have hcop2 : IsCoprime q ((Polynomial.X - 1) ^ (2 ^ (N - 1))) :=
                    (hX1_irr.coprime_iff_not_dvd.mpr hX1).symm.pow_right
                  have hdvd1 : q ∣ 1 :=
                    hcop2.dvd_of_dvd_mul_left
                      (by simpa only [mul_one] using hcop1.dvd_of_dvd_mul_left hq)
                  exfalso
                  have hq1 := hmonic_one q hmon hdvd1
                  rw [hq1, Polynomial.natDegree_one] at hdegd
                  omega
          exact hfac p.natDegree p rfl hp_ne hmp_dvd_frob
            (minpoly.monic (Algebra.IsIntegral.isIntegral D₀))
        obtain ⟨a, b, hp_eq⟩ := hp_split
        have hab_le : a + b ≤ 2 ^ (N - 2) := by
          have hX1_ne : (Polynomial.X - (1 : Polynomial (ZMod 2))) ≠ 0 := by
            rw [← Polynomial.C_1]; exact Polynomial.X_sub_C_ne_zero 1
          have hdeg_p : p.natDegree = a + b := by
            rw [hp_eq, Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero)
              (pow_ne_zero _ hX1_ne), Polynomial.natDegree_pow, Polynomial.natDegree_pow,
              Polynomial.natDegree_X, ← Polynomial.C_1, Polynomial.natDegree_X_sub_C]
            ring
          omega
        rw [hp_eq]
        exact mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega))
      have haeval_q := Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hp_dvd_q
        (minpoly.aeval (ZMod 2) D₀)
      rw [hfrob_poly (N - 2), mul_sub, mul_one, ← pow_add,
        show 2 ^ (N - 2) + 2 ^ (N - 2) = 2 ^ (N - 1) by
          rw [← two_mul, ← pow_succ', show N - 2 + 1 = N - 1 by omega]] at haeval_q
      simp only [map_sub, map_pow, Polynomial.aeval_X, sub_eq_zero] at haeval_q
      change D₀ ^ (2 ^ (N - 2)) * D₀ ^ (2 ^ (N - 2)) = D₀ ^ (2 ^ (N - 2))
      rw [← pow_add, show 2 ^ (N - 2) + 2 ^ (N - 2) = 2 ^ (N - 1) by
        rw [← two_mul, ← pow_succ', show N - 2 + 1 = N - 1 by omega]]
      exact haeval_q
    subst hN3
    have hgord4 :
        matrixOrderG (by decide : 0 < 3)
          ((intEndoJacobianAtZero g).map (Int.castRingHom (ZMod 2))) = 4 := hgord_eq
    obtain ⟨hD4, hgeom⟩ := matrixOrderG_two_pow_three_geom_zero g hgord4
    have hg_mod2 :
        ∀ c : Fin 3, (2 : ℤ) ∣ intPointEquiv 3 (zeroSection (Fin 3) (Spec (.of ℤ)) ≫ g) c := by
      intro c
      have h0 := congrArg (fun Q ↦ affPointEquiv 3 (ZMod 2) Q c) hg_zero
      rw [affPointEquiv_reduceModPPoint, affPointEquiv_reduceModPPoint] at h0
      dsimp only at h0
      rw [intPointEquiv_zeroSection, Pi.zero_apply, Int.cast_zero] at h0
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0
    have hj_le3 := twoAdic_exponent_le_of_geom_zero_four g₁ hg₁_per hg₁_mod
      (by
        have h1 := intEndoJacobianAtZero_iterateEndo_map_zmod (p := 2) g hg_mod2 d₁
        dsimp only [g₁] at *; rw [h1, ← pow_mul, mul_comm d₁ 4, pow_mul, hD4, one_pow])
      (by
        have h1 := intEndoJacobianAtZero_iterateEndo_map_zmod (p := 2) g hg_mod2 d₁
        dsimp only [g₁] at *
        rw [h1]
        set D := (intEndoJacobianAtZero g).map (Int.castRingHom (ZMod 2))
        have hmod4 : ∀ k : ℕ, D ^ k = D ^ (k % 4) := by
          intro k
          conv_lhs => rw [← Nat.div_add_mod k 4, pow_add, pow_mul, hD4, one_pow, one_mul]
        obtain ⟨kd, hkd⟩ := hd₁_odd
        have hperm : ∑ s ∈ Finset.range 4, (D ^ d₁) ^ s = ∑ s ∈ Finset.range 4, D ^ s := by
          refine Finset.sum_bij (fun s _ ↦ (s * d₁) % 4)
            (fun s _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ (by decide))) ?_ ?_ ?_
          · intro s₁ hs₁ s₂ hs₂ heq
            have hs₁4 : s₁ < 4 := Finset.mem_range.mp hs₁
            have hs₂4 : s₂ < 4 := Finset.mem_range.mp hs₂
            have hmod_eq : (s₁ * (2 * kd + 1)) % 4 = (s₂ * (2 * kd + 1)) % 4 := by
              simpa [hkd] using heq
            interval_cases s₁ <;> interval_cases s₂ <;> omega
          · intro b hb
            have hb4 : b < 4 := Finset.mem_range.mp hb
            refine ⟨(b * d₁) % 4, Finset.mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
            have hmod_inv : (((b * (2 * kd + 1)) % 4) * (2 * kd + 1)) % 4 = b := by
              rw [Nat.mul_mod ((b * (2 * kd + 1)) % 4), Nat.mod_mod, ← Nat.mul_mod,
                show b * (2 * kd + 1) * (2 * kd + 1) = 4 * (b * kd * (kd + 1)) + b by ring,
                Nat.mul_add_mod, Nat.mod_eq_of_lt hb4]
            simpa [hkd] using hmod_inv
          · intro s _
            rw [← pow_mul, mul_comm d₁ s, hmod4 (s * d₁)]
        rw [hperm, hgeom])
    omega
  refine ⟨by omega, ?_⟩
  by_cases hN2 : N = 2
  · subst hN2
    have he0_le1 : e₀ ≤ 1 := he0_le
    by_cases he0_0 : e₀ = 0
    · omega
    have he0_1 : e₀ = 1 := by omega
    have hgord_lt : g_ord < 4 := by
      have := matrixOrderG_le (by decide : 0 < 2) D₀; omega
    have hr1 : r = 1 := by
      rw [hr_eq, he0_1] at hgord_lt; omega
    have hgord_2 : g_ord = 2 := by rw [hr_eq, hr1, he0_1]; decide
    have hd₁_dvd2 : d₁ ∣ 2 :=
      dvd_trans ⟨2 ^ e_d, by rw [hd₁_eq, mul_comm]⟩ (hgord_2 ▸ hd_dvd)
    have hd₁_le2 : d₁ ≤ 2 := Nat.le_of_dvd (by decide) hd₁_dvd2
    have hd₁_1 : d₁ = 1 := by obtain ⟨kd, hkd⟩ := hd₁_odd; omega
    have hg_per_2j :
        primitivePeriod (endoPointStep g) (zeroSection (Fin 2) (Spec (.of ℤ))) = 2 ^ j := by
      simpa only [g₁, hd₁_1, iterateEndo_one] using hg₁_per
    have hne8 := twoAdic_plane_period_ne_eight g hg_mod_g hgord_2
    have hj_ne3 : j ≠ 3 := fun hj3 ↦ hne8 (by rw [hg_per_2j, hj3]; rfl)
    omega
  · exact h_ne2 hN2

end ValuationBound

end Papers.arxiv_2310_07404
