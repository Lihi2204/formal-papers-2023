module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Camerlo and Carla Massaza, "Reducibility by polynomial functions", arXiv:2301.12771 (v1),
https://arxiv.org/abs/2301.12771 (published in Journal of Pure and Applied Algebra, 2025,
https://doi.org/10.1016/j.jpaa.2025.107907). Original paper copyright (c) 2023-2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2301_12771.FiniteReductions
public import Papers.arxiv_2301_12771.IncidenceVariety
public import Papers.arxiv_2301_12771.SigmaDimension

import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.Topology.KrullDimension.ClosedCover

/-!
# Cardinality of $\Sigma_m$ and Universal Incidence Strata

This module formalizes the cardinality of $\Sigma_m$ and of its nonempty Zariski-open subsets for
$m \ge 3$, together with the universal incidence strata $\mathcal{W}_{\vec{\ell}\vec{s}\vec{i}}
\subseteq D(f_m) \times D(f_n) \times k^{\gamma + 1}$, their Jacobian smoothness, their exact
Zariski Krull dimension $m + n + \gamma + 1 - n\gamma$, the proper-subvariety containment bound on
$D(f_m)$ and $\Sigma_m$ whenever $(n - 1)\gamma > n + 1$, and the arithmetic classification of the
three exceptional pairs $(n, \gamma) \in \{(2, 2), (3, 2), (2, 3)\}$ in Section 2.5.1 ("Large
antichains and maximal elements") of Riccardo Camerlo and Carla Massaza, *Reducibility by
polynomial functions* (`arXiv:2301.12771v1`, `main.tex`, lines
1631–1670), proved under standard Lean axioms.

## Main declarations

- **Cardinality of $\Sigma_m$ and nonempty open subsets ($m \ge 3$)**:
  `cardinal_mk_le_sigmaFin`, `cardinal_mk_of_isOpen_nonempty_sigmaFin`,
  `cardinal_mk_of_superset_isOpen_nonempty_sigmaFin`, `cardinal_mk_sigmaFin`.
- **Polynomial-image closure dimension and proper closed supersets**:
  `topologicalKrullDim_zariskiClosure_image_polynomialMap_le`,
  `topologicalKrullDim_image_polynomialMap_le`,
  `exists_isClosed_proper_distinctTuple_of_subset_iUnion_polynomialMap`,
  `exists_isClosed_proper_sigmaFin_of_preimage_thetaCompMap`.
- **Universal incidence ambient locus and strata $\mathcal{W}_{\vec{\ell}\vec{s}\vec{i}}$**:
  `UnivCoords`, `univAmbientPoly`, `UnivAmbientSet`, `univAmbientSet_eq_basicOpen`,
  `isOpen_affineZariski_univAmbientSet`, `IsUnivStratumParam`, `IsBlockMultiplicity.blockIdx`,
  `instFiniteUnivStratumParam`, `univStratumPoly`, `eval_univStratumPoly_eq_zero_iff`,
  `UnivIncidStratum`, `isLocallyClosed_univIncidStratum`, `isConstructible_univIncidStratum`,
  `exists_univIncidStratum_nonempty`, `permUnivPoint`.
- **Jacobian smoothness, exact dimension, and proper closed bound for $(n - 1)\gamma > n + 1$**:
  `jacobiMatrixAt_univStratumPoly_inl_inl`, `jacobiMatrixAt_univStratumPoly_inl_inr`,
  `jacobiMatrixAt_univStratumPoly_inr`, `isJacobianSmoothAt_univIncidStratum`,
  `mul_le_univ_dim_of_nonempty`, `ValidDegreeTriple.mul_le_univ_dim`,
  `topologicalKrullDim_univIncidStratum`, `univ_dim_lt_iff`,
  `DegReducibleTupleSet`, `DegReducibleClassSet`,
  `preimage_thetaCompMap_degReducibleClassSet`,
  `degReducibleTupleSet_eq_iUnion_proj_univIncidStratum`,
  `exists_isClosed_proper_superset_reducible_distinctTuple_of_gt`,
  `exists_isClosed_proper_superset_reducible_sigmaFin_of_gt`,
  `exists_isClosed_proper_superset_reducible_of_gt`,
  `not_gt_univ_bound_iff`, `le_of_not_gt_univ_bound`.

## Source correspondence

- Remark on `#\Sigma_m = \kappa` for `m \ge 3` (line 1635) and open-subset cardinality in
  `\label{propactwo}` (line 1641): `cardinal_mk_le_sigmaFin`,
  `cardinal_mk_of_isOpen_nonempty_sigmaFin`,
  `cardinal_mk_of_superset_isOpen_nonempty_sigmaFin`, `cardinal_mk_sigmaFin`.
- Universal incidence strata $\mathcal{W}_{\vec{\ell}\vec{s}\vec{i}}$, Jacobian smoothness,
  exact dimension $m + n + \gamma + 1 - n\gamma$, and `\eqref{23102022}` in the proof of
  `\label{propactwo}` (lines 1654–1670): `UnivCoords`, `UnivAmbientSet`, `IsUnivStratumParam`,
  `univStratumPoly`, `UnivIncidStratum`, `exists_univIncidStratum_nonempty`,
  `degReducibleTupleSet_eq_iUnion_proj_univIncidStratum`,
  `isJacobianSmoothAt_univIncidStratum`, `topologicalKrullDim_univIncidStratum`,
  `univ_dim_lt_iff`, `exists_isClosed_proper_superset_reducible_of_gt`, `not_gt_univ_bound_iff`,
  `le_of_not_gt_univ_bound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_12771

open AlgebraicGeometry Order Polynomial Set TopologicalSpace Topology

/-! ### 1. Cardinality of $\Sigma_m$ and of Nonempty Zariski-Open Subsets ($m \ge 3$) -/

section SigmaFinCardinality

universe u

private lemma cofinite_preimage_update_of_isOpen_affineZariski {k : Type u} [Field k] {d : ℕ}
    {W : Set (Fin d → k)} (hW : @IsOpen (Fin d → k) (affineZariskiTopology k (Fin d)) W)
    {v₀ : Fin d → k} (hv₀ : v₀ ∈ W) (i₀ : Fin d) :
    ((fun t : k ↦ Function.update v₀ i₀ t) ⁻¹' W)ᶜ.Finite := by
  classical
  obtain ⟨I, hI⟩ := isOpen_affineZariski_iff.mp hW
  have hv₀_not : v₀ ∉ MvPolynomial.zeroLocus k I := by
    rw [hI]; exact Set.notMem_compl_iff.mpr hv₀
  rw [MvPolynomial.mem_zeroLocus_iff] at hv₀_not
  push Not at hv₀_not
  obtain ⟨p, hpI, hpv₀⟩ := hv₀_not
  let substPoly : Fin d → Polynomial k :=
    fun j ↦ if j = i₀ then Polynomial.X else Polynomial.C (v₀ j)
  let q : Polynomial k := MvPolynomial.aeval substPoly p
  have hq_eval : ∀ t : k, q.eval t = MvPolynomial.aeval (Function.update v₀ i₀ t) p := fun t ↦ by
    change Polynomial.aeval t (MvPolynomial.aeval substPoly p) = _
    have hcomp := DFunLike.congr_fun
      (MvPolynomial.comp_aeval (R := k) substPoly (Polynomial.aeval t)) p
    simp only [AlgHom.comp_apply] at hcomp
    rw [hcomp]
    congr 1; ext j
    by_cases hj : j = i₀
    · subst hj; simp [substPoly]
    · simp [substPoly, hj]
  have hq_ne : q ≠ 0 := fun h0 ↦ hpv₀ <| by
    have hev := hq_eval (v₀ i₀)
    rw [Function.update_eq_self, h0, Polynomial.eval_zero] at hev
    exact hev.symm
  refine (Finset.finite_toSet q.roots.toFinset).subset fun t ht ↦ ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot.def,
    hq_eval]
  have hmem : Function.update v₀ i₀ t ∈ MvPolynomial.zeroLocus k I := by rw [hI]; exact ht
  exact hmem p hpI

private lemma cardinal_mk_eq_of_compl_finite {k : Type u} [Infinite k] {S : Set k}
    (hfin : Sᶜ.Finite) : Cardinal.mk S = Cardinal.mk k := by
  have hS_inf : S.Infinite := by simpa using hfin.infinite_compl
  have hS_aleph : Cardinal.aleph0 ≤ Cardinal.mk S := Cardinal.aleph0_le_mk_set.mpr hS_inf
  have _ : Finite ↥Sᶜ := hfin.to_subtype
  have hSc_le : Cardinal.mk ↥Sᶜ ≤ Cardinal.mk S :=
    (Cardinal.lt_aleph0_of_finite ↥Sᶜ).le.trans hS_aleph
  rw [← Cardinal.mk_sum_compl S, Cardinal.add_eq_left hS_aleph hSc_le]

/-- Over any infinite field `k`, the cardinality of `SigmaFin k m` is at most `#k`. -/
theorem cardinal_mk_le_sigmaFin (k : Type u) [Field k] [Infinite k] (m : ℕ) :
    Cardinal.mk (SigmaFin k m) ≤ Cardinal.mk k := by
  have hsurj : Cardinal.mk (SigmaFin k m) ≤ Cardinal.mk (DistinctTuple k m) :=
    Cardinal.mk_le_of_surjective (thetaCompMap_surjective k m)
  have hinj : Cardinal.mk (DistinctTuple k m) ≤ Cardinal.mk (Fin m → k) :=
    Cardinal.mk_le_of_injective Subtype.val_injective
  refine hsurj.trans (hinj.trans ?_)
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [Cardinal.mk_eq_one (Fin 0 → k)]
    exact Cardinal.one_lt_aleph0.le.trans (Cardinal.aleph0_le_mk k)
  · rw [Cardinal.mk_arrow]
    simp only [Cardinal.lift_uzero, Cardinal.mk_fin, Cardinal.lift_natCast]
    exact (Cardinal.power_nat_eq (Cardinal.aleph0_le_mk k) (Nat.pos_of_ne_zero hm0)).le

/-- Over an algebraically closed field `k` of characteristic zero, every nonempty Zariski-open
subset `U` of `SigmaFin k m` (`3 ≤ m`) has cardinality `#k`. -/
theorem cardinal_mk_of_isOpen_nonempty_sigmaFin {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {m : ℕ} (hm : 3 ≤ m) {U : Set (SigmaFin k m)} (hU : IsOpen U)
    (hne : U.Nonempty) :
    Cardinal.mk U = Cardinal.mk k := by
  refine le_antisymm ((Cardinal.mk_le_of_injective Subtype.val_injective).trans
    (cardinal_mk_le_sigmaFin k m)) ?_
  let _ : TopologicalSpace (Fin (m - 2) → k) := affineZariskiTopology k (Fin (m - 2))
  have hm2 : 2 ≤ m := by omega
  let V : Set (LambdaTuple k m) := etaPrimeMap ⁻¹' U
  have hV_open : IsOpen V := hU.preimage continuous_etaPrimeMap
  obtain ⟨u₀, hu₀⟩ := hne
  obtain ⟨w₀, hw₀_eq⟩ := etaPrimeMap_surjective hm2 u₀
  have hw₀ : w₀ ∈ V := by change etaPrimeMap w₀ ∈ U; rwa [hw₀_eq]
  obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hV_open
  let W' : Set (Fin (m - 2) → k) := W ∩ LambdaOpenSet k m
  have hW'_open : IsOpen W' := hW_open.inter (isOpen_affineZariski_lambdaOpenSet k m)
  have hw₀' : w₀.1 ∈ W' := by
    have hw₀W : w₀ ∈ Subtype.val ⁻¹' W := hW_eq.symm ▸ hw₀
    exact ⟨hw₀W, w₀.2⟩
  let i₀ : Fin (m - 2) := ⟨0, by omega⟩
  let S : Set k := (fun t : k ↦ Function.update w₀.1 i₀ t) ⁻¹' W'
  have hS_card : Cardinal.mk S = Cardinal.mk k :=
    cardinal_mk_eq_of_compl_finite
      (cofinite_preimage_update_of_isOpen_affineZariski hW'_open hw₀' i₀)
  let φ : ↥S → LambdaTuple k m := fun t ↦ LambdaTuple.mk (Function.update w₀.1 i₀ t.1) t.2.2
  have hφ_inj : Function.Injective φ := fun t₁ t₂ h ↦ Subtype.ext <| by
    simpa [φ] using congrFun (congrArg Subtype.val h) i₀
  have hφ_mem : ∀ t : ↥S, etaPrimeMap (φ t) ∈ U := fun t ↦ by
    change φ t ∈ V; rw [← hW_eq]; exact t.2.1
  let ψ : ↥S → ↥U := fun t ↦ ⟨etaPrimeMap (φ t), hφ_mem t⟩
  let base : Set.range ψ → ↥S := fun y ↦ y.2.choose
  have hbase : ∀ y : Set.range ψ, ψ (base y) = y.1 := fun y ↦ y.2.choose_spec
  have hex_perm : ∀ t : ↥S,
      ∃ σ : Equiv.Perm (Fin m), σ • φ (base ⟨ψ t, ⟨t, rfl⟩⟩) = φ t := fun t ↦
    (etaPrimeMap_eq_iff_exists_smul hm2).mp (congrArg Subtype.val (hbase ⟨ψ t, ⟨t, rfl⟩⟩))
  let P := ULift.{u} (Equiv.Perm (Fin m))
  let emb : ↥S → ↥U × P := fun t ↦ (ψ t, ULift.up (hex_perm t).choose)
  have hemb_inj : Function.Injective emb := fun t₁ t₂ h ↦ by
    have h1 : ψ t₁ = ψ t₂ := congrArg Prod.fst h
    have h2 : (hex_perm t₁).choose = (hex_perm t₂).choose :=
      ULift.up_injective (congrArg Prod.snd h)
    have hb : base ⟨ψ t₁, ⟨t₁, rfl⟩⟩ = base ⟨ψ t₂, ⟨t₂, rfl⟩⟩ :=
      congrArg base (Subtype.ext h1)
    apply hφ_inj
    rw [← (hex_perm t₁).choose_spec, ← (hex_perm t₂).choose_spec, h2, hb]
  have hle_prod : Cardinal.mk k ≤ Cardinal.mk ↥U * Cardinal.mk P := by
    calc
      Cardinal.mk k = Cardinal.mk ↥S := hS_card.symm
      _ ≤ Cardinal.mk (↥U × P) := Cardinal.mk_le_of_injective hemb_inj
      _ = Cardinal.mk ↥U * Cardinal.mk P := by simp [Cardinal.mk_prod]
  have hP_fin : Cardinal.mk P < Cardinal.aleph0 := Cardinal.lt_aleph0_of_finite P
  have _ : Nonempty P := ⟨ULift.up 1⟩
  have hP_ne0 : Cardinal.mk P ≠ 0 := Cardinal.mk_ne_zero P
  have hU_aleph : Cardinal.aleph0 ≤ Cardinal.mk ↥U := by
    by_contra! hlt
    exact not_lt_of_ge ((Cardinal.aleph0_le_mk k).trans hle_prod)
      (Cardinal.mul_lt_aleph0 hlt hP_fin)
  rwa [Cardinal.mul_eq_left hU_aleph (hP_fin.le.trans hU_aleph) hP_ne0] at hle_prod

/-- Over an algebraically closed field `k` of characteristic zero, every subset `S ⊆ SigmaFin k m`
(`3 ≤ m`) containing a nonempty Zariski-open subset `U ⊆ S` has cardinality `#k`. -/
theorem cardinal_mk_of_superset_isOpen_nonempty_sigmaFin {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {m : ℕ} (hm : 3 ≤ m) {U S : Set (SigmaFin k m)} (hU : IsOpen U)
    (hne : U.Nonempty) (hUS : U ⊆ S) :
    Cardinal.mk S = Cardinal.mk k := by
  refine le_antisymm ((Cardinal.mk_le_of_injective Subtype.val_injective).trans
    (cardinal_mk_le_sigmaFin k m)) ?_
  rw [← cardinal_mk_of_isOpen_nonempty_sigmaFin hm hU hne]
  exact Cardinal.mk_le_of_injective (Set.inclusion_injective hUS)

/-- Over an algebraically closed field `k` of characteristic zero, `SigmaFin k m` has cardinality
`#k` for every `3 ≤ m`. -/
theorem cardinal_mk_sigmaFin (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] {m : ℕ}
    (hm : 3 ≤ m) :
    Cardinal.mk (SigmaFin k m) = Cardinal.mk k := by
  obtain ⟨a₀⟩ : Nonempty (DistinctTuple k m) := inferInstance
  have huniv := cardinal_mk_of_isOpen_nonempty_sigmaFin (k := k) hm isOpen_univ
    ⟨thetaCompMap k m a₀, trivial⟩
  rwa [Cardinal.mk_univ] at huniv

end SigmaFinCardinality

/-! ### 2. Polynomial-Image Closure Dimension and Proper Closed Supersets -/

section PolynomialImageClosureBound

/-- Over an algebraically closed field `k` and finite coordinate types `σ, τ`, the Zariski closure
of the image of any Zariski-constructible subset `Z ⊆ σ → k` under a polynomial map
`P : τ → MvPolynomial σ k` has topological Krull dimension at most that of `Z`. -/
theorem topologicalKrullDim_zariskiClosure_image_polynomialMap_le
    {k σ τ : Type*} [Field k] [IsAlgClosed k] [Finite σ] [Finite τ]
    (P : τ → MvPolynomial σ k) {Z : Set (σ → k)}
    (hZ : @Topology.IsConstructible (σ → k) (affineZariskiTopology k σ) Z) :
    @topologicalKrullDim
        {y // y ∈ MvPolynomial.zariskiClosure k ((fun x j ↦ MvPolynomial.aeval x (P j)) '' Z)}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology k τ)) ≤
      @topologicalKrullDim {x // x ∈ Z}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology k σ)) := by
  let _ : TopologicalSpace (σ → k) := affineZariskiTopology k σ
  let _ : TopologicalSpace (τ → k) := affineZariskiTopology k τ
  let f : (σ → k) → (τ → k) := fun x j ↦ MvPolynomial.aeval x (P j)
  have hcl_closed (S : Set (τ → k)) : IsClosed (MvPolynomial.zariskiClosure k S) := by
    rw [← closure_affineZariski_eq_zariskiClosure]; exact isClosed_closure
  let Z₀ : Set (σ → k) := closure Z
  let C' (C : irreducibleComponents Z₀) : Set (σ → k) := Subtype.val '' C.1
  have hC'_closed (C : irreducibleComponents Z₀) : IsClosed (C' C) :=
    isClosed_closure.isClosedEmbedding_subtypeVal.isClosedMap _
      (isClosed_of_mem_irreducibleComponents _ C.2)
  have hC'_irr (C : irreducibleComponents Z₀) : IsIrreducible (C' C) :=
    C.2.1.image _ continuous_subtype_val.continuousOn
  have _ : Finite (irreducibleComponents Z₀) :=
    (NoetherianSpace.finite_irreducibleComponents (α := Z₀)).to_subtype
  let W : Set (τ → k) :=
    ⋃ C : irreducibleComponents Z₀, MvPolynomial.zariskiClosure k (f '' C' C)
  have hW_closed : IsClosed W := isClosed_iUnion_of_finite fun _ ↦ hcl_closed _
  have hfZ_sub : f '' Z ⊆ W := by
    rintro _ ⟨x, hxZ, rfl⟩
    have hx_cl : (⟨x, subset_closure hxZ⟩ : Z₀) ∈ ⋃₀ irreducibleComponents Z₀ := by
      rw [sUnion_irreducibleComponents]; trivial
    obtain ⟨C, hC, hxC⟩ := Set.mem_sUnion.mp hx_cl
    exact Set.mem_iUnion.mpr ⟨⟨C, hC⟩, (MvPolynomial.zariskiClosure k).le_closure _
      ⟨x, ⟨⟨x, subset_closure hxZ⟩, hxC, rfl⟩, rfl⟩⟩
  have hcl_sub : MvPolynomial.zariskiClosure k (f '' Z) ⊆ W := by
    rw [← closure_affineZariski_eq_zariskiClosure]; exact closure_minimal hfZ_sub hW_closed
  refine (topologicalKrullDim_iUnion_le (fun _ ↦ hcl_closed _) hcl_sub).trans (iSup_le fun C ↦ ?_)
  let A := MvPolynomial τ k ⧸ MvPolynomial.vanishingIdeal k (f '' C' C)
  let B := MvPolynomial σ k ⧸ MvPolynomial.vanishingIdeal k (C' C)
  let _ : IsDomain A := (Ideal.Quotient.isDomain_iff_prime _).mpr
    (isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.mp
      (isIrreducible_affineZariski_image_poly P (hC'_irr C)))
  let _ : IsDomain B := (Ideal.Quotient.isDomain_iff_prime _).mpr
    (isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.mp (hC'_irr C))
  have _ : Algebra.FiniteType k A :=
    Algebra.FiniteType.of_surjective _ (Ideal.Quotient.mkₐ_surjective k _)
  have _ : Algebra.FiniteType k B :=
    Algebra.FiniteType.of_surjective _ (Ideal.Quotient.mkₐ_surjective k _)
  let g_pull : MvPolynomial τ k →ₐ[k] B := (Ideal.Quotient.mkₐ k _).comp (MvPolynomial.aeval P)
  have hker (q : MvPolynomial τ k) :
      g_pull q = 0 ↔ q ∈ MvPolynomial.vanishingIdeal k (f '' C' C) := by
    change Ideal.Quotient.mk _ (MvPolynomial.aeval P q) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem]
    simp only [MvPolynomial.mem_vanishingIdeal_iff, Set.mem_image, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun x _ ↦ ?_
    have hcomp := DFunLike.congr_fun (MvPolynomial.comp_aeval (R := k) P (MvPolynomial.aeval x)) q
    change MvPolynomial.aeval x (MvPolynomial.aeval P q) = MvPolynomial.aeval (f x) q at hcomp
    rw [hcomp]
  let ψ : A →ₐ[k] B := Ideal.Quotient.liftₐ _ g_pull fun q hq ↦ (hker q).mpr hq
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]; intro a ha
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
    change ψ (Ideal.Quotient.mk _ q) = 0 at ha; rw [Ideal.Quotient.liftₐ_apply] at ha
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr ((hker q).mp ha)
  have hnat := Cardinal.toNat_le_toNat (lift_trdeg_le_of_injective ψ hψ_inj)
    (Cardinal.lift_lt_aleph0.mpr (trdeg_lt_aleph0_of_finiteType (R := k) (S := B)))
  simp only [Cardinal.toNat_lift] at hnat
  have hle_ring : ringKrullDim A ≤ ringKrullDim B := by
    rw [TauCeti.ringKrullDim_eq_toNat_trdeg k A, TauCeti.ringKrullDim_eq_toNat_trdeg k B]
    exact_mod_cast hnat
  have hcl_eq : Z₀ = MvPolynomial.zariskiClosure k Z := closure_affineZariski_eq_zariskiClosure Z
  calc
    @topologicalKrullDim {y // y ∈ MvPolynomial.zariskiClosure k (f '' C' C)} _
        = ringKrullDim A := by
          rw [topologicalKrullDim_eq_ringKrullDim_vanishingIdeal_of_isClosed (hcl_closed _),
            MvPolynomial.vanishingIdeal_zariskiClosure]
    _ ≤ ringKrullDim B := hle_ring
    _ = @topologicalKrullDim {x // x ∈ C' C} _ :=
          (topologicalKrullDim_eq_ringKrullDim_vanishingIdeal_of_isClosed (hC'_closed C)).symm
    _ ≤ @topologicalKrullDim {x // x ∈ Z₀} _ :=
          topologicalKrullDim_subspace_mono (by rintro _ ⟨w, _, rfl⟩; exact w.2)
    _ = @topologicalKrullDim {x // x ∈ Z} _ := by
          rw [(Homeomorph.setCongr hcl_eq).isHomeomorph.topologicalKrullDim_eq]
          exact (topologicalKrullDim_zariskiClosure_of_isConstructible hZ).symm

/-- Over an algebraically closed field `k` and finite coordinate types `σ, τ`, the image of any
Zariski-constructible subset `Z ⊆ σ → k` under a polynomial map `P : τ → MvPolynomial σ k` has
topological Krull dimension at most that of `Z`. -/
theorem topologicalKrullDim_image_polynomialMap_le
    {k σ τ : Type*} [Field k] [IsAlgClosed k] [Finite σ] [Finite τ]
    (P : τ → MvPolynomial σ k) {Z : Set (σ → k)}
    (hZ : @Topology.IsConstructible (σ → k) (affineZariskiTopology k σ) Z) :
    @topologicalKrullDim
        {y // y ∈ (fun x j ↦ MvPolynomial.aeval x (P j)) '' Z}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology k τ)) ≤
      @topologicalKrullDim {x // x ∈ Z}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology k σ)) := by
  let _ : TopologicalSpace (τ → k) := affineZariskiTopology k τ
  exact (topologicalKrullDim_subspace_mono ((MvPolynomial.zariskiClosure k).le_closure _)).trans
    (topologicalKrullDim_zariskiClosure_image_polynomialMap_le P hZ)

private lemma iSup_lt_natCast_withBot_enat {ι : Type*} {d : ι → WithBot ℕ∞} {m : ℕ}
    (hd : ∀ i : ι, d i < ((m : ℕ) : WithBot ℕ∞)) :
    (⨆ i : ι, d i) < ((m : ℕ) : WithBot ℕ∞) := by
  let b : WithBot ℕ∞ := if m = 0 then ⊥ else ((m - 1 : ℕ) : WithBot ℕ∞)
  have hb_lt : b < ((m : ℕ) : WithBot ℕ∞) := by
    dsimp only [b]
    split_ifs with hm0
    · exact WithBot.bot_lt_coe _
    · exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_natCast.mpr (by omega))
  refine lt_of_le_of_lt (iSup_le fun i ↦ ?_) hb_lt
  have hi := hd i
  cases hx : d i using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe e =>
    rw [hx] at hi
    cases e using ENat.recTopCoe with
    | top => exact absurd (WithBot.coe_lt_coe.mp hi) not_top_lt
    | coe r =>
      have hr : r < m := ENat.natCast_lt_natCast.mp (WithBot.coe_lt_coe.mp hi)
      have hm0 : m ≠ 0 := by omega
      dsimp only [b]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm0]
      exact WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))

/-- If `S ⊆ DistinctTuple k m` has underlying coordinate image covered by finitely many polynomial
images of Zariski-constructible sets `Z i` of Krull dimension strictly less than `m`, then `S` is
contained in a proper Zariski-closed subset of `DistinctTuple k m`. -/
theorem exists_isClosed_proper_distinctTuple_of_subset_iUnion_polynomialMap
    {k ι : Type*} [Field k] [IsAlgClosed k] [Finite ι] {m : ℕ}
    {σ : ι → Type*} [∀ i, Finite (σ i)]
    (P : ∀ i : ι, Fin m → MvPolynomial (σ i) k)
    {Z : ∀ i : ι, Set (σ i → k)}
    (hZ_cons : ∀ i : ι, @Topology.IsConstructible (σ i → k) (affineZariskiTopology k (σ i)) (Z i))
    (hZ_dim : ∀ i : ι,
      @topologicalKrullDim {x // x ∈ Z i}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology k (σ i))) <
        ((m : ℕ) : WithBot ℕ∞))
    {S : Set (DistinctTuple k m)}
    (hS : Subtype.val '' S ⊆ ⋃ i : ι, (fun x j ↦ MvPolynomial.aeval x (P i j)) '' Z i) :
    ∃ F : Set (DistinctTuple k m), IsClosed F ∧ S ⊆ F ∧ F ≠ Set.univ := by
  let _ : TopologicalSpace (Fin m → k) := affineZariskiTopology k (Fin m)
  let W_i : ι → Set (Fin m → k) := fun i ↦
    MvPolynomial.zariskiClosure k ((fun x j ↦ MvPolynomial.aeval x (P i j)) '' Z i)
  have hWi_closed : ∀ i : ι, IsClosed (W_i i) := fun i ↦ by
    dsimp only [W_i]; rw [← closure_affineZariski_eq_zariskiClosure]; exact isClosed_closure
  let W : Set (Fin m → k) := MvPolynomial.zariskiClosure k (Subtype.val '' S)
  have hW_closed : IsClosed W := by
    dsimp only [W]; rw [← closure_affineZariski_eq_zariskiClosure]; exact isClosed_closure
  have hW_sub : W ⊆ ⋃ i : ι, W_i i := by
    dsimp only [W]; rw [← closure_affineZariski_eq_zariskiClosure]
    refine closure_minimal (hS.trans (Set.iUnion_mono fun _ ↦
      (MvPolynomial.zariskiClosure k).le_closure _)) (isClosed_iUnion_of_finite hWi_closed)
  have hW_dim : @topologicalKrullDim {y // y ∈ W} _ < ((m : ℕ) : WithBot ℕ∞) :=
    lt_of_le_of_lt (topologicalKrullDim_iUnion_le hWi_closed hW_sub)
      (iSup_lt_natCast_withBot_enat fun i ↦
        lt_of_le_of_lt
          (topologicalKrullDim_zariskiClosure_image_polynomialMap_le (P i) (hZ_cons i))
          (hZ_dim i))
  have hnot_dense : ¬ @Dense (Fin m → k) (affineZariskiTopology k (Fin m)) (Subtype.val '' S) := by
    apply not_dense_affineZariski_of_topologicalKrullDim_zariskiClosure_lt
    simpa [Nat.card_fin] using hW_dim
  have hW_ne : W ≠ Set.univ := fun huniv ↦
    hnot_dense (dense_affineZariski_iff_zariskiClosure_eq_univ.mpr huniv)
  let F : Set (DistinctTuple k m) := (Subtype.val : DistinctTuple k m → (Fin m → k)) ⁻¹' W
  refine ⟨F, hW_closed.preimage continuous_subtype_val,
    fun a ha ↦ (MvPolynomial.zariskiClosure k).le_closure _ ⟨a, ha, rfl⟩,
    fun hFuniv ↦ hW_ne ?_⟩
  have hsub : DistinctTupleSet k m ⊆ W := fun x hx ↦ by
    have hmem : (⟨x, hx⟩ : DistinctTuple k m) ∈ F := hFuniv ▸ trivial
    exact hmem
  exact Set.eq_univ_of_subset (closure_minimal hsub hW_closed)
    (dense_affineZariski_distinctTupleSet k m).closure_eq

private lemma continuous_smul_linearPoly_distinctTuple {k : Type*} [Field k] {m : ℕ}
    (L : LinearPoly k) :
    Continuous (fun a : DistinctTuple k m ↦ L • a) := by
  let _ : TopologicalSpace (Fin m → k) := affineZariskiTopology k (Fin m)
  let p : Fin m → MvPolynomial (Fin m) k :=
    fun i ↦ MvPolynomial.C L.coeff * MvPolynomial.X i + MvPolynomial.C L.const
  have heq : (Subtype.val : DistinctTuple k m → Fin m → k) ∘
      (fun a : DistinctTuple k m ↦ L • a) =
      (fun x i ↦ MvPolynomial.aeval x (p i)) ∘ Subtype.val := by
    ext a i
    change (L • a).1 i = MvPolynomial.aeval a.1 (p i)
    rw [DistinctTuple.smul_linearPoly_apply, LinearPoly.eval_def]
    simp [p]
  exact Topology.IsInducing.subtypeVal.continuous_iff.mpr
    (heq ▸ (continuous_polynomialMap_affineZariski p).comp continuous_subtype_val)

private lemma continuous_smul_perm_distinctTuple {k : Type*} [Field k] {m : ℕ}
    (σ : Equiv.Perm (Fin m)) :
    Continuous (fun a : DistinctTuple k m ↦ σ • a) := by
  let _ : TopologicalSpace (Fin m → k) := affineZariskiTopology k (Fin m)
  exact Topology.IsInducing.subtypeVal.continuous_iff.mpr
    ((continuous_precomp_affineZariski σ.symm).comp continuous_subtype_val)

/-- Over an algebraically closed field `k` of characteristic zero, if the preimage
`thetaCompMap k m ⁻¹' T` of `T ⊆ SigmaFin k m` is contained in a proper Zariski-closed subset of
`DistinctTuple k m`, then `T` itself is contained in a proper Zariski-closed subset of
`SigmaFin k m`. -/
theorem exists_isClosed_proper_sigmaFin_of_preimage_thetaCompMap
    {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {m : ℕ} {T : Set (SigmaFin k m)}
    (hpre : ∃ F₀ : Set (DistinctTuple k m),
      IsClosed F₀ ∧ thetaCompMap k m ⁻¹' T ⊆ F₀ ∧ F₀ ≠ Set.univ) :
    ∃ F : Set (SigmaFin k m), IsClosed F ∧ T ⊆ F ∧ F ≠ Set.univ := by
  obtain ⟨F₀, hF₀_closed, hF₀_sub, hF₀_ne⟩ := hpre
  let S : Set (DistinctTuple k m) := thetaCompMap k m ⁻¹' T
  let C : Set (DistinctTuple k m) := closure S
  have hC_ne : C ≠ Set.univ := fun huniv ↦
    hF₀_ne (Set.eq_univ_of_subset (closure_minimal hF₀_sub hF₀_closed) huniv)
  have hsat : thetaCompMap k m ⁻¹' (thetaCompMap k m '' C) = C := by
    refine Subset.antisymm (fun b ⟨a, haC, hab⟩ ↦ ?_) (Set.subset_preimage_image _ _)
    obtain ⟨L, σ, rfl⟩ := thetaCompMap_eq_iff.mp hab
    let g : DistinctTuple k m → DistinctTuple k m := fun x ↦ σ • (L • x)
    have hg_cont : Continuous g :=
      (continuous_smul_perm_distinctTuple σ).comp (continuous_smul_linearPoly_distinctTuple L)
    have hg_S : g '' S ⊆ S := by
      rintro _ ⟨x, hxS, rfl⟩
      change thetaCompMap k m (σ • (L • x)) ∈ T
      rwa [thetaCompMap_smul_perm, thetaCompMap_smul_linearPoly]
    exact closure_mono hg_S (image_closure_subset_closure_image hg_cont ⟨a, haC, rfl⟩)
  refine ⟨thetaCompMap k m '' C, ?_, ?_, fun huniv ↦ hC_ne ?_⟩
  · rw [← (isQuotientMap_thetaCompMap k m).isClosed_preimage, hsat]; exact isClosed_closure
  · intro Ξ hΞ
    obtain ⟨a, rfl⟩ := thetaCompMap_surjective k m Ξ
    exact ⟨a, subset_closure hΞ, rfl⟩
  · rw [← hsat, huniv, Set.preimage_univ]

end PolynomialImageClosureBound

/-! ### 3. Universal Incidence Strata $\mathcal{W}_{\vec{\ell}\vec{s}\vec{i}}$ -/

section UniversalIncidenceStrata

/-- Coordinate index type `(Fin m ⊕ Fin n) ⊕ Fin (γ + 1)` for
$k^m \times k^n \times k^{\gamma + 1}$. -/
abbrev UnivCoords (m n γ : ℕ) : Type := (Fin m ⊕ Fin n) ⊕ Fin (γ + 1)

/-- Coordinate embedding `Fin m ⊕ Fin (γ + 1) → UnivCoords m n γ` selecting the node coordinates
`a_1, …, a_m` and polynomial coefficients `c_0, …, c_γ`. -/
def univCoordAC {m n γ : ℕ} : Fin m ⊕ Fin (γ + 1) → UnivCoords m n γ
  | Sum.inl j => Sum.inl (Sum.inl j)
  | Sum.inr d => Sum.inr d

@[simp, grind =]
theorem univCoordAC_inl {m n γ : ℕ} (j : Fin m) :
    (univCoordAC (Sum.inl j) : UnivCoords m n γ) = Sum.inl (Sum.inl j) := rfl

@[simp, grind =]
theorem univCoordAC_inr {m n γ : ℕ} (d : Fin (γ + 1)) :
    (univCoordAC (Sum.inr d) : UnivCoords m n γ) = Sum.inr d := rfl

private lemma univCoordAC_injective {m n γ : ℕ} :
    Function.Injective (univCoordAC : Fin m ⊕ Fin (γ + 1) → UnivCoords m n γ) := by
  rintro (j₁ | d₁) (j₂ | d₂) h
  · exact congrArg Sum.inl (Sum.inl.inj (Sum.inl.inj h))
  · exact Sum.inl_ne_inr h |>.elim
  · exact Sum.inr_ne_inl h |>.elim
  · exact congrArg Sum.inr (Sum.inr.inj h)

/-- Defining polynomial $f_m(a) \cdot f_n(b)$ cutting out the ambient basic open locus
$D(f_m) \times D(f_n) \times k^{\gamma + 1}$ inside `UnivCoords m n γ → k`. -/
noncomputable def univAmbientPoly (k : Type*) [CommRing k] (m n γ : ℕ) :
    MvPolynomial (UnivCoords m n γ) k :=
  MvPolynomial.rename (Sum.inl ∘ Sum.inl : Fin m → UnivCoords m n γ)
      (MvPolynomial.diffProdPoly m k) *
    MvPolynomial.rename (Sum.inl ∘ Sum.inr : Fin n → UnivCoords m n γ)
      (MvPolynomial.diffProdPoly n k)

theorem univAmbientPoly_def (k : Type*) [CommRing k] (m n γ : ℕ) :
    univAmbientPoly k m n γ =
      MvPolynomial.rename (Sum.inl ∘ Sum.inl : Fin m → UnivCoords m n γ)
          (MvPolynomial.diffProdPoly m k) *
        MvPolynomial.rename (Sum.inl ∘ Sum.inr : Fin n → UnivCoords m n γ)
          (MvPolynomial.diffProdPoly n k) := rfl

/-- Ambient open set $D(f_m) \times D(f_n) \times k^{\gamma + 1}$ inside `UnivCoords m n γ → k`,
consisting of triples `(a, b, c)` where `a` has `m` distinct coordinates and `b` has `n` distinct
coordinates. -/
def UnivAmbientSet (k : Type*) [Field k] (m n γ : ℕ) : Set (UnivCoords m n γ → k) :=
  {z | (z ∘ (Sum.inl ∘ Sum.inl)) ∈ DistinctTupleSet k m ∧
    (z ∘ (Sum.inl ∘ Sum.inr)) ∈ DistinctTupleSet k n}

theorem univAmbientSet_def (k : Type*) [Field k] (m n γ : ℕ) :
    UnivAmbientSet k m n γ =
      {z | (z ∘ (Sum.inl ∘ Sum.inl)) ∈ DistinctTupleSet k m ∧
        (z ∘ (Sum.inl ∘ Sum.inr)) ∈ DistinctTupleSet k n} := rfl

@[simp, grind =]
theorem mem_univAmbientSet_iff {k : Type*} [Field k] {m n γ : ℕ}
    {z : UnivCoords m n γ → k} :
    z ∈ UnivAmbientSet k m n γ ↔
      (z ∘ (Sum.inl ∘ Sum.inl)) ∈ DistinctTupleSet k m ∧
        (z ∘ (Sum.inl ∘ Sum.inr)) ∈ DistinctTupleSet k n := Iff.rfl

/-- `UnivAmbientSet k m n γ` is the single principal basic open locus associated with
`univAmbientPoly k m n γ`. -/
theorem univAmbientSet_eq_basicOpen (k : Type*) [Field k] (m n γ : ℕ) :
    UnivAmbientSet k m n γ =
      {z : UnivCoords m n γ → k | MvPolynomial.aeval z (univAmbientPoly k m n γ) ≠ 0} := by
  ext z
  simp only [mem_univAmbientSet_iff, univAmbientPoly_def, Set.mem_ofPred_eq, map_mul,
    mul_ne_zero_iff, MvPolynomial.aeval_rename, DistinctTupleSet.mem_iff]
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval_eq]
  rfl

/-- `UnivAmbientSet k m n γ` is open in the affine Zariski topology on `UnivCoords m n γ → k`. -/
theorem isOpen_affineZariski_univAmbientSet (k : Type*) [Field k] (m n γ : ℕ) :
    @IsOpen (UnivCoords m n γ → k) (affineZariskiTopology k (UnivCoords m n γ))
      (UnivAmbientSet k m n γ) := by
  rw [univAmbientSet_eq_basicOpen]
  exact isOpen_affineZariski_basicOpen _

/-- Admissible parameter triple `(ℓ, s, idx)` for a universal incidence stratum
$\mathcal{W}_{\vec{\ell}\vec{s}\vec{i}}$, consisting of block lengths `ℓ` and derivative orders `s`
satisfying `IsBlockMultiplicity n m γ ℓ s` together with a surjective target-index map
`idx : Fin m → Fin n`. -/
def IsUnivStratumParam (n m γ : ℕ) (ℓ : Fin n → ℕ) (s : Fin m → ℕ) (idx : Fin m → Fin n) :
    Prop :=
  IsBlockMultiplicity n m γ ℓ s ∧ Function.Surjective idx

theorem isUnivStratumParam_def (n m γ : ℕ) (ℓ : Fin n → ℕ) (s : Fin m → ℕ)
    (idx : Fin m → Fin n) :
    IsUnivStratumParam n m γ ℓ s idx =
      (IsBlockMultiplicity n m γ ℓ s ∧ Function.Surjective idx) := rfl

@[simp, grind =]
theorem isUnivStratumParam_iff {n m γ : ℕ} {ℓ : Fin n → ℕ} {s : Fin m → ℕ}
    {idx : Fin m → Fin n} :
    IsUnivStratumParam n m γ ℓ s idx ↔
      IsBlockMultiplicity n m γ ℓ s ∧ Function.Surjective idx := Iff.rfl

/-- Underlying `IsBlockMultiplicity n m γ ℓ s` witness of `IsUnivStratumParam`. -/
theorem IsUnivStratumParam.blockMultiplicity {n m γ : ℕ} {ℓ : Fin n → ℕ} {s : Fin m → ℕ}
    {idx : Fin m → Fin n} (hp : IsUnivStratumParam n m γ ℓ s idx) :
    IsBlockMultiplicity n m γ ℓ s := hp.1

/-- Surjectivity of `idx : Fin m → Fin n` under `IsUnivStratumParam`. -/
theorem IsUnivStratumParam.surjective {n m γ : ℕ} {ℓ : Fin n → ℕ} {s : Fin m → ℕ}
    {idx : Fin m → Fin n} (hp : IsUnivStratumParam n m γ ℓ s idx) :
    Function.Surjective idx := hp.2

/-- Canonical surjective block-index map `Fin m → Fin n` associated with
`h : IsBlockMultiplicity n m γ ℓ s`. -/
def IsBlockMultiplicity.blockIdx {n m γ : ℕ} {ℓ : Fin n → ℕ} {s : Fin m → ℕ}
    (h : IsBlockMultiplicity n m γ ℓ s) (j : Fin m) : Fin n :=
  ((stratumBlockEquiv h.sum_block_eq).symm j).1

@[simp, grind =]
theorem IsBlockMultiplicity.blockIdx_apply {n m γ : ℕ} {ℓ : Fin n → ℕ} {s : Fin m → ℕ}
    (h : IsBlockMultiplicity n m γ ℓ s) (j : Fin m) :
    h.blockIdx j = ((stratumBlockEquiv h.sum_block_eq).symm j).1 := rfl

/-- `h.blockIdx` is surjective onto `Fin n` because every block length `ℓ i` is positive. -/
theorem IsBlockMultiplicity.surjective_blockIdx {n m γ : ℕ} {ℓ : Fin n → ℕ} {s : Fin m → ℕ}
    (h : IsBlockMultiplicity n m γ ℓ s) :
    Function.Surjective h.blockIdx := fun i ↦
  ⟨stratumBlockEquiv h.sum_block_eq ⟨i, ⟨0, h.pos i⟩⟩, by simp⟩

/-- Every `h : IsBlockMultiplicity n m γ ℓ s` defines an admissible universal stratum parameter
with `idx = h.blockIdx`. -/
theorem IsBlockMultiplicity.isUnivStratumParam_blockIdx {n m γ : ℕ} {ℓ : Fin n → ℕ}
    {s : Fin m → ℕ} (h : IsBlockMultiplicity n m γ ℓ s) :
    IsUnivStratumParam n m γ ℓ s h.blockIdx :=
  ⟨h, h.surjective_blockIdx⟩

/-- For fixed `(n, m, γ)`, there are only finitely many admissible `(ℓ, s, idx)` triples satisfying
`IsUnivStratumParam n m γ ℓ s idx`. -/
instance instFiniteUnivStratumParam (n m γ : ℕ) :
    Finite {p : (Fin n → ℕ) × (Fin m → ℕ) × (Fin m → Fin n) //
      IsUnivStratumParam n m γ p.1 p.2.1 p.2.2} := by
  refine Finite.of_injective
    (fun p : {p : (Fin n → ℕ) × (Fin m → ℕ) × (Fin m → Fin n) //
        IsUnivStratumParam n m γ p.1 p.2.1 p.2.2} ↦
      ((⟨(p.1.1, p.1.2.1), p.2.1⟩ :
          {q : (Fin n → ℕ) × (Fin m → ℕ) // IsBlockMultiplicity n m γ q.1 q.2}),
       p.1.2.2))
    fun p₁ p₂ heq ↦ ?_
  dsimp only at heq
  have h0 := Prod.mk.inj heq
  have h1 := Prod.mk.inj (congrArg Subtype.val h0.1)
  exact Subtype.ext (Prod.ext h1.1 (Prod.ext h1.2 h0.2))

/-- Defining polynomial system for the universal incidence stratum
$\mathcal{W}_{\vec{\ell}\vec{s}\vec{i}}$ in variables `(a_1, …, a_m, b_1, …, b_n, c_0, …, c_γ)`. -/
noncomputable def univStratumPoly {k : Type*} [CommRing k] {m n : ℕ} (γ : ℕ)
    (s : Fin m → ℕ) (idx : Fin m → Fin n) (p : (j : Fin m) × Fin (s j + 1)) :
    MvPolynomial (UnivCoords m n γ) k :=
  MvPolynomial.rename univCoordAC (derivTermPoly m γ p.1 p.2.1) -
    if p.2.1 = 0 then MvPolynomial.X (Sum.inl (Sum.inr (idx p.1))) else 0

theorem univStratumPoly_def {k : Type*} [CommRing k] {m n : ℕ} (γ : ℕ)
    (s : Fin m → ℕ) (idx : Fin m → Fin n) :
    (univStratumPoly γ s idx : _ → MvPolynomial (UnivCoords m n γ) k) = fun p ↦
      MvPolynomial.rename univCoordAC (derivTermPoly m γ p.1 p.2.1) -
        if p.2.1 = 0 then MvPolynomial.X (Sum.inl (Sum.inr (idx p.1))) else 0 := rfl

theorem univStratumPoly_apply {k : Type*} [CommRing k] {m n : ℕ} (γ : ℕ)
    (s : Fin m → ℕ) (idx : Fin m → Fin n) (p : (j : Fin m) × Fin (s j + 1)) :
    (univStratumPoly γ s idx p : MvPolynomial (UnivCoords m n γ) k) =
      MvPolynomial.rename univCoordAC (derivTermPoly m γ p.1 p.2.1) -
        if p.2.1 = 0 then MvPolynomial.X (Sum.inl (Sum.inr (idx p.1))) else 0 := rfl

/-- Vanishing of `univStratumPoly γ s idx p` at `z = (a, b, c)` is equivalent to vanishing of the
`p.2.1`-th derivative of `Matrix.polyOfCoeff c - C (b (idx p.1))` at `a p.1`. -/
theorem eval_univStratumPoly_eq_zero_iff {k : Type*} [Field k] {m n γ : ℕ}
    {s : Fin m → ℕ} {idx : Fin m → Fin n} {z : UnivCoords m n γ → k}
    (p : (j : Fin m) × Fin (s j + 1)) :
    MvPolynomial.eval z (univStratumPoly γ s idx p) = 0 ↔
      ((Polynomial.derivative^[p.2.1])
        (Matrix.polyOfCoeff (z ∘ Sum.inr) -
          Polynomial.C (z (Sum.inl (Sum.inr (idx p.1)))))).eval
          (z (Sum.inl (Sum.inl p.1))) = 0 := by
  have hac_inr : (z ∘ univCoordAC) ∘ Sum.inr = z ∘ Sum.inr := rfl
  rw [univStratumPoly_apply, map_sub, MvPolynomial.eval_rename, eval_derivTermPoly, hac_inr]
  rcases eq_or_ne p.2.1 0 with h0 | hpos
  · simp [h0, sub_eq_zero]
  · obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    have hiter :
        (Polynomial.derivative^[u + 1])
          (Matrix.polyOfCoeff (z ∘ Sum.inr) -
            Polynomial.C (z (Sum.inl (Sum.inr (idx p.1))))) =
          (Polynomial.derivative^[u + 1]) (Matrix.polyOfCoeff (z ∘ Sum.inr)) := by
      rw [Function.iterate_succ_apply, Polynomial.derivative_sub, Polynomial.derivative_C,
        sub_zero, ← Function.iterate_succ_apply]
    rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hpos, map_zero, sub_zero, hu, hiter]
    rfl

/-- The universal incidence stratum $\mathcal{W}_{\vec{\ell}\vec{s}\vec{i}} \subseteq D(f_m) \times
D(f_n) \times k^{\gamma + 1}$ cut out inside `UnivAmbientSet k m n γ` by
`univStratumPoly γ s idx`. -/
noncomputable def UnivIncidStratum (k : Type*) [Field k] {n m : ℕ} (γ : ℕ)
    (s : Fin m → ℕ) (idx : Fin m → Fin n) : Set (UnivCoords m n γ → k) :=
  MvPolynomial.zeroLocus k (Ideal.span (Set.range (univStratumPoly (k := k) γ s idx))) ∩
    UnivAmbientSet k m n γ

theorem univIncidStratum_def (k : Type*) [Field k] {n m : ℕ} (γ : ℕ)
    (s : Fin m → ℕ) (idx : Fin m → Fin n) :
    UnivIncidStratum k γ s idx =
      MvPolynomial.zeroLocus k (Ideal.span (Set.range (univStratumPoly (k := k) γ s idx))) ∩
        UnivAmbientSet k m n γ := rfl

@[simp, grind =]
theorem mem_univIncidStratum_iff {k : Type*} [Field k] {n m γ : ℕ}
    {s : Fin m → ℕ} {idx : Fin m → Fin n} {z : UnivCoords m n γ → k} :
    z ∈ UnivIncidStratum k γ s idx ↔
      (∀ p : (j : Fin m) × Fin (s j + 1), MvPolynomial.eval z (univStratumPoly γ s idx p) = 0) ∧
        z ∈ UnivAmbientSet k m n γ := by
  rw [univIncidStratum_def, Set.mem_inter_iff, ← Ideal.affineZeroLocus_eq_zeroLocus,
    Ideal.mem_affineZeroLocus_span_range_iff]

/-- `UnivIncidStratum k γ s idx` is locally closed in the affine Zariski topology on
`UnivCoords m n γ → k`. -/
theorem isLocallyClosed_univIncidStratum (k : Type*) [Field k] {n m : ℕ} (γ : ℕ)
    (s : Fin m → ℕ) (idx : Fin m → Fin n) :
    @IsLocallyClosed (UnivCoords m n γ → k) (affineZariskiTopology k (UnivCoords m n γ))
      (UnivIncidStratum k γ s idx) := by
  let _ : TopologicalSpace (UnivCoords m n γ → k) := affineZariskiTopology k (UnivCoords m n γ)
  rw [univIncidStratum_def, Set.inter_comm]
  exact ⟨_, _, isOpen_affineZariski_univAmbientSet k m n γ,
    isClosed_affineZariski_zeroLocus _, rfl⟩

/-- `UnivIncidStratum k γ s idx` is Zariski-constructible in `UnivCoords m n γ → k`. -/
theorem isConstructible_univIncidStratum (k : Type*) [Field k] {n m : ℕ} (γ : ℕ)
    (s : Fin m → ℕ) (idx : Fin m → Fin n) :
    @Topology.IsConstructible (UnivCoords m n γ → k) (affineZariskiTopology k (UnivCoords m n γ))
      (UnivIncidStratum k γ s idx) := by
  let _ : TopologicalSpace (UnivCoords m n γ → k) := affineZariskiTopology k (UnivCoords m n γ)
  rw [univIncidStratum_def]
  exact (isConstructible_affineZariski_of_isClosed (isClosed_affineZariski_zeroLocus _)).inter
    (isConstructible_affineZariski_of_isOpen (isOpen_affineZariski_univAmbientSet k m n γ))

/-- Under `ValidDegreeTriple n m γ` over an algebraically closed field `k` of characteristic zero,
there exists an admissible parameter triple `(ℓ, s, idx)` for which `UnivIncidStratum k γ s idx` is
nonempty. -/
theorem exists_univIncidStratum_nonempty (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    {n m γ : ℕ} (hvt : ValidDegreeTriple n m γ) :
    ∃ (ℓ : Fin n → ℕ) (s : Fin m → ℕ) (idx : Fin m → Fin n),
      IsUnivStratumParam n m γ ℓ s idx ∧ (UnivIncidStratum k γ s idx).Nonempty := by
  obtain ⟨b⟩ : Nonempty (DistinctTuple k n) := inferInstance
  rcases validDegreeTriple_iff.mp hvt with ⟨hn, hnm, hlo, hhi⟩
  obtain ⟨z₀, hz₀⟩ := incidVariety_nonempty hn hnm hlo hhi (thetaMap k n b).2
  change z₀ ∈ IncidVariety k m γ (Set.range b.1) at hz₀
  rw [incidVariety_eq_iUnion_strata hn hnm b.injective, Set.mem_iUnion₂] at hz₀
  obtain ⟨_, ⟨⟨ℓ, s⟩, hbm⟩, w, hw, _⟩ := hz₀
  obtain ⟨hw_eqs, hw_amb⟩ := mem_incidStratum_iff.mp hw
  refine ⟨ℓ, s, hbm.blockIdx, hbm.isUnivStratumParam_blockIdx,
    Sum.elim (Sum.elim (w ∘ Sum.inl) b.1) (w ∘ Sum.inr), ?_⟩
  rw [mem_univIncidStratum_iff]
  refine ⟨fun q ↦ ?_, ⟨hw_amb, b.2⟩⟩
  rw [eval_univStratumPoly_eq_zero_iff]
  exact (eval_incidStratumPoly_eq_zero_iff q).mp (hw_eqs q)

private theorem exists_perm_incidStratum_of_mem_univIncidStratum
    {k : Type*} [Field k] [CharZero k] {n m γ : ℕ} (hn : 2 ≤ n)
    {ℓ : Fin n → ℕ} {s : Fin m → ℕ} {idx : Fin m → Fin n}
    (hp : IsUnivStratumParam n m γ ℓ s idx) {z : UnivCoords m n γ → k}
    (hz : z ∈ UnivIncidStratum k γ s idx) :
    ∃ (ℓ' : Fin n → ℕ) (σ : Equiv.Perm (Fin m)) (h' : IsBlockMultiplicity n m γ ℓ' (s ∘ σ)),
      (∀ j : Fin m, idx (σ j) = h'.blockIdx j) ∧
        Sum.elim ((z ∘ (Sum.inl ∘ Sum.inl)) ∘ σ) (z ∘ Sum.inr) ∈
          IncidStratum (z ∘ (Sum.inl ∘ Sum.inr)) h' := by
  classical
  obtain ⟨hz_eq, hz_a, hz_b⟩ := mem_univIncidStratum_iff.mp hz
  set a : Fin m → k := z ∘ (Sum.inl ∘ Sum.inl)
  set b : Fin n → k := z ∘ (Sum.inl ∘ Sum.inr)
  set c : Fin (γ + 1) → k := z ∘ Sum.inr
  set P : Polynomial k := Matrix.polyOfCoeff c
  have ha_inj : Function.Injective a := DistinctTupleSet.mem_iff_injective.mp hz_a
  have hb_inj : Function.Injective b := DistinctTupleSet.mem_iff_injective.mp hz_b
  have hev_j : ∀ j : Fin m, P.eval (a j) = b (idx j) := fun j ↦ by
    have hj := (eval_univStratumPoly_eq_zero_iff ⟨j, ⟨0, Nat.zero_lt_succ _⟩⟩).mp
      (hz_eq ⟨j, ⟨0, Nat.zero_lt_succ _⟩⟩)
    exact sub_eq_zero.mp (by simpa [a, b, c, P] using hj)
  have hsub_ne : ∀ i : Fin n, P - Polynomial.C (b i) ≠ 0 := fun i h0 ↦ by
    let i' : Fin n := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hii' : i' ≠ i := by
      intro heq
      have hval : (i' : ℕ) = i.1 := congrArg Fin.val heq
      by_cases hi0 : i.1 = 0
      · simp [i', hi0] at hval
      · simp [i', hi0] at hval; exact hi0 hval.symm
    obtain ⟨j', hj'⟩ := hp.surjective i'
    have hev1 : P.eval (a j') = b i' := by rw [hev_j j', hj']
    have hev2 : P.eval (a j') = b i := by
      simpa [sub_eq_zero] using congrArg (Polynomial.eval (a j')) h0
    exact hii' (hb_inj (hev1.symm.trans hev2))
  let F : Fin n → Finset (Fin m) := fun i ↦ Finset.univ.filter (fun j : Fin m ↦ idx j = i)
  have hF_pos : ∀ i : Fin n, 0 < (F i).card := fun i ↦ by
    obtain ⟨j, hj⟩ := hp.surjective i
    exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let ℓ' : Fin n → ℕ := fun i ↦ (F i).card
  have hF_disj : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint F :=
    fun i₁ _ i₂ _ hne ↦ Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ hne <|
      (Finset.mem_filter.mp hj₁).2.symm.trans (Finset.mem_filter.mp hj₂).2
  have hF_biU : Finset.univ.biUnion F = Finset.univ := by ext j; simp [F]
  have hℓ'_sum : ∑ i : Fin n, ℓ' i = m := by
    dsimp only [ℓ']; rw [← Finset.card_biUnion hF_disj, hF_biU, Finset.card_fin]
  let φ : ((i : Fin n) × Fin (ℓ' i)) → Fin m := fun q ↦ ((F q.1).equivFin.symm q.2).1
  have hφ_inj : Function.Injective φ := by
    intro ⟨i₁, u₁⟩ ⟨i₂, u₂⟩ heq
    have hm₁ : φ ⟨i₁, u₁⟩ ∈ F i₁ := ((F i₁).equivFin.symm u₁).2
    have hm₂ : φ ⟨i₁, u₁⟩ ∈ F i₂ := heq.symm ▸ ((F i₂).equivFin.symm u₂).2
    have hi : i₁ = i₂ := by
      by_contra hne
      exact Finset.disjoint_left.mp (hF_disj (Finset.mem_coe.mpr (Finset.mem_univ _))
        (Finset.mem_coe.mpr (Finset.mem_univ _)) hne) hm₁ hm₂
    subst hi
    exact Sigma.ext rfl (heq_of_eq ((F i₁).equivFin.symm.injective (Subtype.ext heq)))
  let eφ : ((i : Fin n) × Fin (ℓ' i)) ≃ Fin m :=
    Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr
      ⟨hφ_inj, by rw [Fintype.card_sigma, Fintype.card_fin]; simpa using hℓ'_sum⟩)
  let σ : Equiv.Perm (Fin m) := (stratumBlockEquiv hℓ'_sum).symm.trans eφ
  have hidx_σ : ∀ (i : Fin n) (u : Fin (ℓ' i)),
      idx (σ (stratumBlockEquiv hℓ'_sum ⟨i, u⟩)) = i := fun i u ↦ by
    have hσ_app : σ (stratumBlockEquiv hℓ'_sum ⟨i, u⟩) = ((F i).equivFin.symm u).1 := by
      simp [σ, eφ, φ]
    rw [hσ_app]; exact (Finset.mem_filter.mp ((F i).equivFin.symm u).2).2
  have hP_deg_le : P.natDegree ≤ γ := by
    by_cases hP0 : P = 0
    · simp [hP0]
    · have hlt := Polynomial.mem_degreeLT.mp (Matrix.polyOfCoeff_mem_degreeLT c)
      rw [Polynomial.degree_eq_natDegree hP0] at hlt
      exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hlt)
  have hS_le : ∀ i : Fin n,
      ∑ u : Fin (ℓ' i), (s (σ (stratumBlockEquiv hℓ'_sum ⟨i, u⟩)) + 1) ≤ γ := fun i ↦ by
    let Q_i : Polynomial k :=
      ∏ u : Fin (ℓ' i),
        (Polynomial.X - Polynomial.C (a (σ (stratumBlockEquiv hℓ'_sum ⟨i, u⟩)))) ^
          (s (σ (stratumBlockEquiv hℓ'_sum ⟨i, u⟩)) + 1)
    have hQ_dvd : Q_i ∣ (P - Polynomial.C (b i)) := by
      refine Fintype.prod_dvd_of_coprime ?_ fun u ↦ ?_
      · intro u₁ u₂ hne
        change IsCoprime _ _
        have hinj_u : a (σ (stratumBlockEquiv hℓ'_sum ⟨i, u₁⟩)) ≠
            a (σ (stratumBlockEquiv hℓ'_sum ⟨i, u₂⟩)) := fun hv ↦ hne
          (eq_of_heq (Sigma.mk.inj_iff.mp
            ((stratumBlockEquiv hℓ'_sum).injective (σ.injective (ha_inj hv)))).2)
        exact (Polynomial.pairwise_coprime_X_sub_C Function.injective_id hinj_u).pow
      · let j := σ (stratumBlockEquiv hℓ'_sum ⟨i, u⟩)
        rw [← Matrix.forall_eval_iterate_derivative_eq_zero_iff_pow_dvd]
        intro v
        have hv := (eval_univStratumPoly_eq_zero_iff ⟨j, v⟩).mp (hz_eq ⟨j, v⟩)
        rwa [hidx_σ i u] at hv
    have hQ_deg : Q_i.natDegree =
        ∑ u : Fin (ℓ' i), (s (σ (stratumBlockEquiv hℓ'_sum ⟨i, u⟩)) + 1) := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun u _ ↦ (Polynomial.monic_X_sub_C _).pow _]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    have hd := Polynomial.natDegree_le_of_dvd hQ_dvd (hsub_ne i)
    rw [hQ_deg, Polynomial.natDegree_sub_C] at hd
    exact hd.trans hP_deg_le
  have hS_total :
      ∑ i : Fin n, ∑ u : Fin (ℓ' i), (s (σ (stratumBlockEquiv hℓ'_sum ⟨i, u⟩)) + 1) = n * γ := by
    rw [← Fintype.sum_sigma (f := fun q : (i : Fin n) × Fin (ℓ' i) ↦
        s (σ (stratumBlockEquiv hℓ'_sum q)) + 1),
      Equiv.sum_comp (stratumBlockEquiv hℓ'_sum) (fun j ↦ s (σ j) + 1),
      Equiv.sum_comp σ (fun j ↦ s j + 1)]
    exact hp.blockMultiplicity.sum_add_one_eq
  have hS_eq : ∀ i : Fin n,
      ∑ u : Fin (ℓ' i), ((s ∘ σ) (stratumBlockEquiv hℓ'_sum ⟨i, u⟩) + 1) = γ := fun i₀ ↦ by
    dsimp only [Function.comp_apply]
    by_contra hne_γ
    have hlt_i₀ := lt_of_le_of_ne (hS_le i₀) hne_γ
    have hsum_lt := Finset.sum_lt_sum (fun i _ ↦ hS_le i) ⟨i₀, Finset.mem_univ i₀, hlt_i₀⟩
    rw [hS_total, Finset.sum_const, Finset.card_fin, smul_eq_mul] at hsum_lt
    exact lt_irrefl (n * γ) hsum_lt
  have hbm' : IsBlockMultiplicity n m γ ℓ' (s ∘ σ) := ⟨hF_pos, hℓ'_sum, hS_eq⟩
  have hℓ'_eq : hbm'.sum_block_eq = hℓ'_sum := Subsingleton.elim _ _
  have hidx_eq : ∀ j : Fin m, idx (σ j) = hbm'.blockIdx j := fun j ↦ by
    rw [IsBlockMultiplicity.blockIdx_apply, hℓ'_eq]
    rcases hsym : (stratumBlockEquiv hℓ'_sum).symm j with ⟨i, u⟩
    have hj : stratumBlockEquiv hℓ'_sum ⟨i, u⟩ = j := by rw [← hsym, Equiv.apply_symm_apply]
    rw [← hj]; exact hidx_σ i u
  refine ⟨ℓ', σ, hbm', hidx_eq, ?_⟩
  rw [mem_incidStratum_iff]
  refine ⟨fun q ↦ ?_, DistinctTupleSet.mem_iff_injective.mpr (ha_inj.comp σ.injective)⟩
  rw [eval_incidStratumPoly_eq_zero_iff (h := hbm')]
  have hinr : (Sum.elim (a ∘ σ) c) ∘ Sum.inr = c := rfl
  have hinl : (Sum.elim (a ∘ σ) c) (Sum.inl q.1) = a (σ q.1) := rfl
  rw [hinr, hinl, ← IsBlockMultiplicity.blockIdx_apply hbm', ← hidx_eq q.1]
  exact (eval_univStratumPoly_eq_zero_iff ⟨σ q.1, ⟨q.2.1, q.2.2⟩⟩).mp
    (hz_eq ⟨σ q.1, ⟨q.2.1, q.2.2⟩⟩)

/-- Coordinate-permutation action of `σ : Equiv.Perm (Fin m)` on `UnivCoords m n γ → k` permuting
the `a`-coordinates `(a, b, c) ↦ (a ∘ σ.symm, b, c)`. -/
def permUnivPoint {k : Type*} {m n γ : ℕ} (σ : Equiv.Perm (Fin m))
    (z : UnivCoords m n γ → k) : UnivCoords m n γ → k :=
  z ∘ Equiv.sumCongr (Equiv.sumCongr σ.symm (Equiv.refl (Fin n))) (Equiv.refl (Fin (γ + 1)))

theorem permUnivPoint_def {k : Type*} {m n γ : ℕ} (σ : Equiv.Perm (Fin m))
    (z : UnivCoords m n γ → k) :
    permUnivPoint σ z =
      z ∘ Equiv.sumCongr (Equiv.sumCongr σ.symm (Equiv.refl (Fin n)))
        (Equiv.refl (Fin (γ + 1))) := rfl

@[simp, grind =]
theorem permUnivPoint_apply_inl_inl {k : Type*} {m n γ : ℕ} (σ : Equiv.Perm (Fin m))
    (z : UnivCoords m n γ → k) (j : Fin m) :
    permUnivPoint σ z (Sum.inl (Sum.inl j)) = z (Sum.inl (Sum.inl (σ.symm j))) := rfl

@[simp, grind =]
theorem permUnivPoint_apply_inl_inr {k : Type*} {m n γ : ℕ} (σ : Equiv.Perm (Fin m))
    (z : UnivCoords m n γ → k) (i : Fin n) :
    permUnivPoint σ z (Sum.inl (Sum.inr i)) = z (Sum.inl (Sum.inr i)) := rfl

@[simp, grind =]
theorem permUnivPoint_apply_inr {k : Type*} {m n γ : ℕ} (σ : Equiv.Perm (Fin m))
    (z : UnivCoords m n γ → k) (d : Fin (γ + 1)) :
    permUnivPoint σ z (Sum.inr d) = z (Sum.inr d) := rfl

end UniversalIncidenceStrata

/-! ### 4. Jacobian Smoothness, Exact Dimension, and Proper Closed Bound for
$(n - 1)\gamma > n + 1$ -/

section JacobianDimensionAndBound

private theorem pderiv_rename_of_injective {σ τ R : Type*} [CommSemiring R]
    {ι : σ → τ} (hι : Function.Injective ι) (w : σ) (f : MvPolynomial σ R) :
    MvPolynomial.pderiv (ι w) (MvPolynomial.rename ι f) =
      MvPolynomial.rename ι (MvPolynomial.pderiv w f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C _ => simp
  | add g₁ g₂ hg₁ hg₂ => rw [map_add, map_add, map_add, map_add, hg₁, hg₂]
  | mul_X g v hg =>
    rw [map_mul, MvPolynomial.rename_X, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul,
      map_add, map_mul, MvPolynomial.rename_X, hg, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]
    congr 1
    by_cases hwv : w = v
    · subst hwv; simp
    · simp [hwv, hι.ne hwv]

/-- Entry of `TauCeti.jacobiMatrixAt (univStratumPoly γ s idx) z` in an `a`-coordinate column
`Sum.inl (Sum.inl j')`. -/
theorem jacobiMatrixAt_univStratumPoly_inl_inl {k : Type*} [Field k] {m n γ : ℕ}
    (s : Fin m → ℕ) (idx : Fin m → Fin n) (z : UnivCoords m n γ → k)
    (p : (j : Fin m) × Fin (s j + 1)) (j' : Fin m) :
    TauCeti.jacobiMatrixAt (univStratumPoly γ s idx) z p (Sum.inl (Sum.inl j')) =
      if j' = p.1 then
        ((Polynomial.derivative^[p.2.1 + 1]) (Matrix.polyOfCoeff (z ∘ Sum.inr))).eval
          (z (Sum.inl (Sum.inl p.1)))
      else 0 := by
  rw [TauCeti.jacobiMatrixAt_apply, univStratumPoly_apply, map_sub]
  change MvPolynomial.eval z
    (MvPolynomial.pderiv (univCoordAC (Sum.inl j'))
      (MvPolynomial.rename univCoordAC (derivTermPoly m γ p.1 p.2.1)) -
      MvPolynomial.pderiv (Sum.inl (Sum.inl j'))
        (if p.2.1 = 0 then MvPolynomial.X (Sum.inl (Sum.inr (idx p.1))) else 0)) = _
  have hb0 : MvPolynomial.pderiv (Sum.inl (Sum.inl j') : UnivCoords m n γ)
      (if p.2.1 = 0 then MvPolynomial.X (Sum.inl (Sum.inr (idx p.1)))
       else (0 : MvPolynomial (UnivCoords m n γ) k)) = 0 := by split_ifs <;> simp
  rw [hb0, sub_zero, pderiv_rename_of_injective univCoordAC_injective, MvPolynomial.eval_rename,
    pderiv_inl_derivTermPoly]
  split_ifs
  · exact (eval_derivTermPoly m γ p.1 (p.2.1 + 1) (z ∘ univCoordAC)).trans rfl
  · simp

/-- Entry of `TauCeti.jacobiMatrixAt (univStratumPoly γ s idx) z` in a `b`-coordinate column
`Sum.inl (Sum.inr i)`. -/
theorem jacobiMatrixAt_univStratumPoly_inl_inr {k : Type*} [Field k] {m n γ : ℕ}
    (s : Fin m → ℕ) (idx : Fin m → Fin n) (z : UnivCoords m n γ → k)
    (p : (j : Fin m) × Fin (s j + 1)) (i : Fin n) :
    TauCeti.jacobiMatrixAt (univStratumPoly γ s idx) z p (Sum.inl (Sum.inr i)) =
      if p.2.1 = 0 ∧ idx p.1 = i then -1 else 0 := by
  have hnot_mem : ∀ f : MvPolynomial (Fin m ⊕ Fin (γ + 1)) k,
      MvPolynomial.pderiv (Sum.inl (Sum.inr i) : UnivCoords m n γ)
        (MvPolynomial.rename univCoordAC f) = 0 := fun f ↦ by
    induction f using MvPolynomial.induction_on with
    | C _ => simp
    | add g₁ g₂ hg₁ hg₂ => rw [map_add, map_add, hg₁, hg₂, add_zero]
    | mul_X g w hg =>
      have hne : univCoordAC w ≠ (Sum.inl (Sum.inr i) : UnivCoords m n γ) := by
        cases w <;> simp [univCoordAC]
      rw [map_mul, MvPolynomial.rename_X, MvPolynomial.pderiv_mul, hg, zero_mul, zero_add,
        MvPolynomial.pderiv_X, Pi.single_eq_of_ne hne, mul_zero]
  rw [TauCeti.jacobiMatrixAt_apply, univStratumPoly_apply, map_sub, hnot_mem, zero_sub, map_neg]
  by_cases hp0 : p.2.1 = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp0 h, MvPolynomial.pderiv_X]
    by_cases hidx : idx p.1 = i
    · subst hidx; simp [hp0]
    · simp [hp0, hidx]
  · simp [hp0]

/-- Entry of `TauCeti.jacobiMatrixAt (univStratumPoly γ s idx) z` in a polynomial-coefficient
column `Sum.inr d`. -/
theorem jacobiMatrixAt_univStratumPoly_inr {k : Type*} [Field k] {m n γ : ℕ}
    (s : Fin m → ℕ) (idx : Fin m → Fin n) (z : UnivCoords m n γ → k)
    (p : (j : Fin m) × Fin (s j + 1)) (d : Fin (γ + 1)) :
    TauCeti.jacobiMatrixAt (univStratumPoly γ s idx) z p (Sum.inr d) =
      Matrix.confluentVandermondeBlock (γ + 1) s (z ∘ (Sum.inl ∘ Sum.inl)) p d := by
  rw [TauCeti.jacobiMatrixAt_apply, univStratumPoly_apply, map_sub]
  change MvPolynomial.eval z
    (MvPolynomial.pderiv (univCoordAC (Sum.inr d))
      (MvPolynomial.rename univCoordAC (derivTermPoly m γ p.1 p.2.1)) -
      MvPolynomial.pderiv (Sum.inr d)
        (if p.2.1 = 0 then MvPolynomial.X (Sum.inl (Sum.inr (idx p.1))) else 0)) = _
  have hb0 : MvPolynomial.pderiv (Sum.inr d : UnivCoords m n γ)
      (if p.2.1 = 0 then MvPolynomial.X (Sum.inl (Sum.inr (idx p.1)))
       else (0 : MvPolynomial (UnivCoords m n γ) k)) = 0 := by split_ifs <;> simp
  rw [hb0, sub_zero, pderiv_rename_of_injective univCoordAC_injective, MvPolynomial.eval_rename,
    pderiv_inr_derivTermPoly, Matrix.confluentVandermondeBlock_apply_eq_descFactorial]
  simp [Function.comp_apply]

/-- At every point `z ∈ UnivIncidStratum k γ s idx` (`2 ≤ n`), `univStratumPoly γ s idx` is
Jacobian-smooth (`MvPolynomial.IsJacobianSmoothAt`). -/
theorem isJacobianSmoothAt_univIncidStratum {k : Type*} [Field k] [CharZero k]
    {n m γ : ℕ} (hn : 2 ≤ n) {ℓ : Fin n → ℕ} {s : Fin m → ℕ} {idx : Fin m → Fin n}
    (hp : IsUnivStratumParam n m γ ℓ s idx) {z : UnivCoords m n γ → k}
    (hz : z ∈ UnivIncidStratum k γ s idx) :
    MvPolynomial.IsJacobianSmoothAt (univStratumPoly γ s idx) z := by
  obtain ⟨ℓ', σ, h', _, hz'⟩ := exists_perm_incidStratum_of_mem_univIncidStratum hn hp hz
  obtain ⟨hz_eq, _, hz_b⟩ := mem_univIncidStratum_iff.mp hz
  have hb_inj : Function.Injective (z ∘ (Sum.inl ∘ Sum.inr)) :=
    DistinctTupleSet.mem_iff_injective.mp hz_b
  have hsmooth' := isJacobianSmoothAt_incidStratum hn hb_inj h' hz'
  rw [MvPolynomial.isJacobianSmoothAt_iff_mulVec_surjective] at hsmooth' ⊢
  refine ⟨TauCeti.mem_affineZeroLocus.mpr hz_eq, fun y ↦ ?_⟩
  let z' : (Fin m ⊕ Fin (γ + 1)) → k :=
    Sum.elim ((z ∘ (Sum.inl ∘ Sum.inl)) ∘ σ) (z ∘ Sum.inr)
  obtain ⟨w', hw'⟩ := hsmooth'.2 (fun q : (j : Fin m) × Fin ((s ∘ σ) j + 1) ↦ y ⟨σ q.1, q.2⟩)
  let w : UnivCoords m n γ → k :=
    Sum.elim (Sum.elim (fun j ↦ w' (Sum.inl (σ.symm j))) (fun _ ↦ 0)) (fun d ↦ w' (Sum.inr d))
  refine ⟨w, ?_⟩
  ext ⟨j₀, u⟩
  obtain ⟨j, rfl⟩ := σ.surjective j₀
  have hw'_q := congrFun hw' ⟨j, u⟩
  change ∑ x : UnivCoords m n γ,
    TauCeti.jacobiMatrixAt (univStratumPoly γ s idx) z ⟨σ j, u⟩ x * w x = y ⟨σ j, u⟩
  change ∑ x : Fin m ⊕ Fin (γ + 1),
    TauCeti.jacobiMatrixAt (incidStratumPoly (z ∘ (Sum.inl ∘ Sum.inr)) h') z' ⟨j, u⟩ x * w' x =
      y ⟨σ j, u⟩ at hw'_q
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  rw [Fintype.sum_sum_type] at hw'_q
  have hb_sum : ∑ i : Fin n,
      TauCeti.jacobiMatrixAt (univStratumPoly γ s idx) z ⟨σ j, u⟩ (Sum.inl (Sum.inr i)) *
        w (Sum.inl (Sum.inr i)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [w]
  have ha_sum : ∑ j₁ : Fin m,
      TauCeti.jacobiMatrixAt (univStratumPoly γ s idx) z ⟨σ j, u⟩ (Sum.inl (Sum.inl j₁)) *
        w (Sum.inl (Sum.inl j₁)) =
      ∑ j' : Fin m,
        TauCeti.jacobiMatrixAt (incidStratumPoly (z ∘ (Sum.inl ∘ Sum.inr)) h') z' ⟨j, u⟩
          (Sum.inl j') * w' (Sum.inl j') := by
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    have hw_eq : w (Sum.inl (Sum.inl (σ j'))) = w' (Sum.inl j') := by simp [w]
    rw [hw_eq]
    congr 1
    rw [jacobiMatrixAt_univStratumPoly_inl_inl, jacobiMatrixAt_incidStratumPoly_inl]
    by_cases hjj : j' = j
    · subst hjj; simp [z']
    · simp [hjj, σ.injective.ne hjj]
  have hc_sum : ∑ d : Fin (γ + 1),
      TauCeti.jacobiMatrixAt (univStratumPoly γ s idx) z ⟨σ j, u⟩ (Sum.inr d) * w (Sum.inr d) =
      ∑ d : Fin (γ + 1),
        TauCeti.jacobiMatrixAt (incidStratumPoly (z ∘ (Sum.inl ∘ Sum.inr)) h') z' ⟨j, u⟩
          (Sum.inr d) * w' (Sum.inr d) := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    change TauCeti.jacobiMatrixAt (univStratumPoly γ s idx) z ⟨σ j, u⟩ (Sum.inr d) *
      w' (Sum.inr d) = _
    congr 1
    rw [jacobiMatrixAt_univStratumPoly_inr, jacobiMatrixAt_incidStratumPoly_inr,
      Matrix.confluentVandermondeBlock_apply_eq_descFactorial,
      Matrix.confluentVandermondeBlock_apply_eq_descFactorial]
    rfl
  rw [hb_sum, add_zero, ha_sum, hc_sum, hw'_q]

/-- On any nonempty universal incidence stratum `UnivIncidStratum k γ s idx` (`2 ≤ n`), the number
of defining equations `n * γ` is at most the ambient dimension `m + n + γ + 1`. -/
theorem mul_le_univ_dim_of_nonempty {k : Type*} [Field k] [CharZero k]
    {n m γ : ℕ} (hn : 2 ≤ n) {ℓ : Fin n → ℕ} {s : Fin m → ℕ} {idx : Fin m → Fin n}
    (hp : IsUnivStratumParam n m γ ℓ s idx) (hne : (UnivIncidStratum k γ s idx).Nonempty) :
    n * γ ≤ m + n + γ + 1 := by
  obtain ⟨z, hz⟩ := hne
  have hrank := (MvPolynomial.isJacobianSmoothAt_iff.mp
    (isJacobianSmoothAt_univIncidStratum hn hp hz)).2
  have hle := Matrix.rank_le_card_width (TauCeti.jacobiMatrixAt (univStratumPoly γ s idx) z)
  have hcard_cod : Fintype.card ((j : Fin m) × Fin (s j + 1)) = n * γ := by
    rw [Fintype.card_sigma]
    simpa [Fintype.card_fin] using hp.blockMultiplicity.sum_add_one_eq
  have hcard_dom : Fintype.card (UnivCoords m n γ) = m + n + γ + 1 := by
    simp only [UnivCoords, Fintype.card_sum, Fintype.card_fin]; omega
  omega

/-- Under `ValidDegreeTriple n m γ`, `n * γ ≤ m + n + γ + 1` always holds. -/
theorem ValidDegreeTriple.mul_le_univ_dim {n m γ : ℕ} (hvt : ValidDegreeTriple n m γ) :
    n * γ ≤ m + n + γ + 1 := by
  rcases validDegreeTriple_iff.mp hvt with ⟨hn, _, hlo, _⟩
  have hmul : γ * (n - 1) = n * γ - γ := by rw [Nat.mul_sub_one γ n, mul_comm]
  have hge : γ ≤ n * γ := Nat.le_mul_of_pos_left γ (by omega)
  omega

/-- Over an algebraically closed field `k` of characteristic zero, every nonempty universal
incidence stratum `UnivIncidStratum k γ s idx` (`2 ≤ n`) has Zariski Krull dimension
`m + n + γ + 1 - n * γ`. -/
theorem topologicalKrullDim_univIncidStratum {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {n m γ : ℕ} (hn : 2 ≤ n) {ℓ : Fin n → ℕ} {s : Fin m → ℕ} {idx : Fin m → Fin n}
    (hp : IsUnivStratumParam n m γ ℓ s idx) (hne : (UnivIncidStratum k γ s idx).Nonempty) :
    @topologicalKrullDim {z // z ∈ UnivIncidStratum k γ s idx}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology k (UnivCoords m n γ))) =
      ((m + n + γ + 1 - n * γ : ℕ) : WithBot ℕ∞) := by
  let _ : TopologicalSpace (UnivCoords m n γ → k) := affineZariskiTopology k (UnivCoords m n γ)
  have hbasic : UnivIncidStratum k γ s idx =
      MvPolynomial.zeroLocus k (Ideal.span (Set.range (univStratumPoly (k := k) γ s idx))) ∩
        {z : UnivCoords m n γ → k | MvPolynomial.aeval z (univAmbientPoly k m n γ) ≠ 0} := by
    rw [univIncidStratum_def, univAmbientSet_eq_basicOpen]
  have hdim := topologicalKrullDim_zeroLocus_inter_basicOpen_eq_of_jacobianSmooth
    (univStratumPoly (k := k) γ s idx) (univAmbientPoly k m n γ) (hbasic ▸ hne)
    (fun z hz ↦ isJacobianSmoothAt_univIncidStratum hn hp (hbasic.symm ▸ hz))
  rw [(Homeomorph.setCongr hbasic).isHomeomorph.topologicalKrullDim_eq, hdim]
  congr 1
  have hcard_dom : Fintype.card (UnivCoords m n γ) = m + n + γ + 1 := by
    simp only [UnivCoords, Fintype.card_sum, Fintype.card_fin]; omega
  have hcard_cod : Fintype.card ((j : Fin m) × Fin (s j + 1)) = n * γ := by
    rw [Fintype.card_sigma]
    simpa [Fintype.card_fin] using hp.blockMultiplicity.sum_add_one_eq
  rw [hcard_dom, hcard_cod]

/-- Equivalence between `m + n + γ + 1 - n * γ < m` and `n + 1 < (n - 1) * γ` whenever `1 ≤ n` and
`n * γ ≤ m + n + γ + 1`. -/
theorem univ_dim_lt_iff {n m γ : ℕ} (hn : 1 ≤ n) (hle : n * γ ≤ m + n + γ + 1) :
    m + n + γ + 1 - n * γ < m ↔ n + 1 < (n - 1) * γ := by
  have hsub : (n - 1) * γ = n * γ - γ := by
    rw [mul_comm (n - 1) γ, Nat.mul_sub_one γ n, mul_comm γ n]
  have hge : γ ≤ n * γ := Nat.le_mul_of_pos_left γ (by omega)
  omega

/-- Locus of distinct `m`-tuples `a : DistinctTuple k m` whose coordinate set `Set.range a.1` is
polynomially reducible to some `n`-element set `B ∈ FinSubsetSet k n` by a polynomial of exact
degree `γ`. -/
def DegReducibleTupleSet (k : Type*) [Field k] (n m γ : ℕ) : Set (DistinctTuple k m) :=
  {a | ∃ B ∈ FinSubsetSet k n, ∃ P : Polynomial k,
    P.natDegree = γ ∧ Set.range a.1 = P.eval ⁻¹' B}

theorem degReducibleTupleSet_def (k : Type*) [Field k] (n m γ : ℕ) :
    DegReducibleTupleSet k n m γ =
      {a | ∃ B ∈ FinSubsetSet k n, ∃ P : Polynomial k,
        P.natDegree = γ ∧ Set.range a.1 = P.eval ⁻¹' B} := rfl

@[simp, grind =]
theorem mem_degReducibleTupleSet_iff {k : Type*} [Field k] {n m γ : ℕ}
    {a : DistinctTuple k m} :
    a ∈ DegReducibleTupleSet k n m γ ↔
      ∃ B ∈ FinSubsetSet k n, ∃ P : Polynomial k,
        P.natDegree = γ ∧ Set.range a.1 = P.eval ⁻¹' B := Iff.rfl

/-- Locus of polynomial classes `Ξ : SigmaFin k m` belonging to `PredClassesDeg k n m γ Θ` for
some target class `Θ : SigmaFin k n`. -/
def DegReducibleClassSet (k : Type*) [Field k] (n m γ : ℕ) : Set (SigmaFin k m) :=
  {Ξ | ∃ Θ : SigmaFin k n, Ξ ∈ PredClassesDeg k n m γ Θ}

theorem degReducibleClassSet_def (k : Type*) [Field k] (n m γ : ℕ) :
    DegReducibleClassSet k n m γ =
      {Ξ | ∃ Θ : SigmaFin k n, Ξ ∈ PredClassesDeg k n m γ Θ} := rfl

@[simp, grind =]
theorem mem_degReducibleClassSet_iff {k : Type*} [Field k] {n m γ : ℕ}
    {Ξ : SigmaFin k m} :
    Ξ ∈ DegReducibleClassSet k n m γ ↔
      ∃ Θ : SigmaFin k n, Ξ ∈ PredClassesDeg k n m γ Θ := Iff.rfl

/-- Over an algebraically closed field of characteristic zero, the preimage of
`DegReducibleClassSet k n m γ` under `thetaCompMap k m` is `DegReducibleTupleSet k n m γ`. -/
theorem preimage_thetaCompMap_degReducibleClassSet {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] (n m γ : ℕ) :
    thetaCompMap k m ⁻¹' DegReducibleClassSet k n m γ = DegReducibleTupleSet k n m γ := by
  ext a
  simp only [Set.mem_preimage, mem_degReducibleClassSet_iff, mem_degReducibleTupleSet_iff]
  constructor
  · rintro ⟨Θ, hmem⟩
    obtain ⟨B, hB, hBΘ⟩ := Θ.exists_rep
    have hB_mk : PolyClass.mk B = Θ.1 := congrArg Subtype.val hBΘ
    have ha_mk : PolyClass.mk (Set.range a.1) = (thetaCompMap k m a).1 := rfl
    obtain ⟨P, hdeg, hpre⟩ := (mem_predClassesDeg_iff_of_rep hB_mk ha_mk).mp hmem
    exact ⟨B, hB, P, hdeg, hpre⟩
  · rintro ⟨B, hB, P, hdeg, hpre⟩
    exact ⟨SigmaFin.mk B hB, B, rfl, Set.range a.1, rfl, P, hdeg, hpre⟩

/-- For `2 ≤ n < m`, the coordinate image `Subtype.val '' DegReducibleTupleSet k n m γ` equals the
union over all `σ : Equiv.Perm (Fin m)` and admissible `(ℓ, s, idx)` triples of the `a`-coordinate
projections of `permUnivPoint σ '' UnivIncidStratum k γ p.1.2.1 p.1.2.2`. -/
theorem degReducibleTupleSet_eq_iUnion_proj_univIncidStratum
    {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {n m γ : ℕ} (hn : 2 ≤ n) (hnm : n < m) :
    (Subtype.val : DistinctTuple k m → Fin m → k) '' DegReducibleTupleSet k n m γ =
      ⋃ (σ : Equiv.Perm (Fin m))
        (p : {p : (Fin n → ℕ) × (Fin m → ℕ) × (Fin m → Fin n) //
          IsUnivStratumParam n m γ p.1 p.2.1 p.2.2}),
        (fun z : UnivCoords m n γ → k ↦ z ∘ (Sum.inl ∘ Sum.inl)) ''
          (permUnivPoint σ '' UnivIncidStratum k γ p.1.2.1 p.1.2.2) := by
  refine Subset.antisymm ?_ (Set.iUnion₂_subset fun σ p ↦ ?_)
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨B, hB, P, hdeg, hpre⟩ := mem_degReducibleTupleSet_iff.mp ha
    obtain ⟨b, hb_eq⟩ := thetaMap_surjective k n ⟨B, hB⟩
    have hB_rng : B = Set.range b.1 := (congrArg Subtype.val hb_eq).symm
    obtain ⟨_, hhi⟩ := natDegree_bounds_of_preimage_finSubsetSet hn hnm (thetaMap k m a).2 hB hpre
    have hγ1 : 1 ≤ γ := by rw [hdeg] at hhi; nlinarith
    have hPne : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
    have hdegLT : P ∈ Polynomial.degreeLT k (γ + 1) := by
      rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hPne, hdeg]
      exact_mod_cast Nat.lt_succ_self γ
    let c : Fin (γ + 1) → k := (Matrix.polyOfCoeffLinearEquiv (R := k) (γ + 1)).symm ⟨P, hdegLT⟩
    have hc : Matrix.polyOfCoeff c = P :=
      congrArg Subtype.val ((Matrix.polyOfCoeffLinearEquiv (R := k) (γ + 1)).apply_symm_apply
        ⟨P, hdegLT⟩)
    have hmem_incid : Sum.elim a.1 c ∈ IncidVariety k m γ (Set.range b.1) := by
      refine ⟨a.2, ?_, ?_⟩
      · simpa [hc] using hdeg
      · simpa [hc, ← hB_rng] using hpre
    rw [incidVariety_eq_iUnion_strata hn hnm b.injective, Set.mem_iUnion₂] at hmem_incid
    obtain ⟨σ, ⟨⟨ℓ, s⟩, hbm⟩, w, hw, hw_eq⟩ := hmem_incid
    obtain ⟨hw_eqs, hw_amb⟩ := mem_incidStratum_iff.mp hw
    let z₀ : UnivCoords m n γ → k := Sum.elim (Sum.elim (w ∘ Sum.inl) b.1) (w ∘ Sum.inr)
    refine Set.mem_iUnion₂.mpr ⟨σ, ⟨(ℓ, s, hbm.blockIdx), hbm.isUnivStratumParam_blockIdx⟩,
      permUnivPoint σ z₀, ⟨z₀, ?_, rfl⟩, ?_⟩
    · rw [mem_univIncidStratum_iff]
      refine ⟨fun q ↦ ?_, ⟨hw_amb, b.2⟩⟩
      rw [eval_univStratumPoly_eq_zero_iff]
      exact (eval_incidStratumPoly_eq_zero_iff q).mp (hw_eqs q)
    · ext j
      have hj := congrFun hw_eq (Sum.inl j)
      simpa [z₀] using hj
  · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨ℓ', τ, h', _, hw'⟩ := exists_perm_incidStratum_of_mem_univIncidStratum hn p.2 hw
    have hb_inj : Function.Injective (w ∘ (Sum.inl ∘ Sum.inr)) :=
      DistinctTupleSet.mem_iff_injective.mp hw.2.2
    have hmem := mem_incidVariety_iff.mp (incidStratum_subset_incidVariety hn hb_inj h' hw')
    have ha_inj : Function.Injective (w ∘ (Sum.inl ∘ Sum.inl)) :=
      DistinctTupleSet.mem_iff_injective.mp hw.2.1
    let a_σ : DistinctTuple k m :=
      ⟨permUnivPoint σ w ∘ (Sum.inl ∘ Sum.inl),
        DistinctTupleSet.mem_iff_injective.mpr (ha_inj.comp σ.symm.injective)⟩
    refine ⟨a_σ, ?_, rfl⟩
    change a_σ ∈ DegReducibleTupleSet k n m γ
    rw [mem_degReducibleTupleSet_iff]
    refine ⟨Set.range (w ∘ (Sum.inl ∘ Sum.inr)),
      (thetaMap k n ⟨w ∘ (Sum.inl ∘ Sum.inr), hw.2.2⟩).2,
      Matrix.polyOfCoeff (w ∘ Sum.inr), hmem.2.1, ?_⟩
    have hrng_τ : Set.range ((w ∘ (Sum.inl ∘ Sum.inl)) ∘ τ) =
        Set.range (w ∘ (Sum.inl ∘ Sum.inl)) := by
      rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
    have hrng_σ : Set.range a_σ.1 = Set.range (w ∘ (Sum.inl ∘ Sum.inl)) := by
      change Set.range ((w ∘ (Sum.inl ∘ Sum.inl)) ∘ σ.symm) = _
      rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
    rw [hrng_σ, ← hrng_τ]
    exact hmem.2.2

/-- Whenever `2 ≤ n`, `n < m`, and `n + 1 < (n - 1) * γ`, `DegReducibleTupleSet k n m γ` is
contained in a proper Zariski-closed subset of `DistinctTuple k m`. -/
theorem exists_isClosed_proper_superset_reducible_distinctTuple_of_gt
    {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {n m γ : ℕ}
    (hn : 2 ≤ n) (hnm : n < m) (hgt : n + 1 < (n - 1) * γ) :
    ∃ F : Set (DistinctTuple k m), IsClosed F ∧
      {a : DistinctTuple k m | ∃ B ∈ FinSubsetSet k n, ∃ P : Polynomial k,
        P.natDegree = γ ∧ Set.range a.1 = P.eval ⁻¹' B} ⊆ F ∧
      F ≠ Set.univ := by
  let Idx := Equiv.Perm (Fin m) ×
    {p : (Fin n → ℕ) × (Fin m → ℕ) × (Fin m → Fin n) //
      IsUnivStratumParam n m γ p.1 p.2.1 p.2.2}
  let P_proj : Idx → Fin m → MvPolynomial (UnivCoords m n γ) k :=
    fun q j ↦ MvPolynomial.X (Sum.inl (Sum.inl (q.1.symm j)))
  let Z_str : Idx → Set (UnivCoords m n γ → k) := fun q ↦
    UnivIncidStratum k γ q.2.1.2.1 q.2.1.2.2
  have hcons : ∀ q : Idx,
      @Topology.IsConstructible (UnivCoords m n γ → k)
        (affineZariskiTopology k (UnivCoords m n γ)) (Z_str q) :=
    fun q ↦ isConstructible_univIncidStratum k γ q.2.1.2.1 q.2.1.2.2
  have hdim_lt : ∀ q : Idx,
      @topologicalKrullDim {z // z ∈ Z_str q}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology k (UnivCoords m n γ))) <
        ((m : ℕ) : WithBot ℕ∞) := fun q ↦ by
    let _ : TopologicalSpace (UnivCoords m n γ → k) := affineZariskiTopology k (UnivCoords m n γ)
    by_cases hne : (Z_str q).Nonempty
    · rw [topologicalKrullDim_univIncidStratum hn q.2.2 hne]
      have hle := mul_le_univ_dim_of_nonempty hn q.2.2 hne
      exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_natCast.mpr
        ((univ_dim_lt_iff (by omega) hle).mpr hgt))
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have _ : IsEmpty (IrreducibleCloseds {z // z ∈ Z_str q}) :=
        ⟨fun C ↦ by obtain ⟨⟨x, hx⟩, _⟩ := C.isIrreducible.nonempty; rw [hne] at hx; exact hx⟩
      rw [topologicalKrullDim, Order.krullDim_eq_bot]
      exact WithBot.bot_lt_coe _
  have hcov : (Subtype.val : DistinctTuple k m → Fin m → k) '' DegReducibleTupleSet k n m γ ⊆
      ⋃ q : Idx, (fun z j ↦ MvPolynomial.aeval z (P_proj q j)) '' Z_str q := by
    rw [degReducibleTupleSet_eq_iUnion_proj_univIncidStratum hn hnm]
    intro x hx
    obtain ⟨σ, p, _, ⟨w, hw, rfl⟩, rfl⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion.mpr ⟨(σ, p), w, hw, funext fun j ↦ by simp [P_proj]⟩
  exact exists_isClosed_proper_distinctTuple_of_subset_iUnion_polynomialMap
    P_proj hcons hdim_lt hcov

/-- Whenever `2 ≤ n`, `n < m`, and `n + 1 < (n - 1) * γ`,
`{Ξ : SigmaFin k m | ∃ Θ : SigmaFin k n, Ξ ∈ PredClassesDeg k n m γ Θ}` is contained in a proper
Zariski-closed subset of `SigmaFin k m`. -/
theorem exists_isClosed_proper_superset_reducible_sigmaFin_of_gt
    {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {n m γ : ℕ}
    (hn : 2 ≤ n) (hnm : n < m) (hgt : n + 1 < (n - 1) * γ) :
    ∃ F : Set (SigmaFin k m), IsClosed F ∧
      {Ξ : SigmaFin k m | ∃ Θ : SigmaFin k n, Ξ ∈ PredClassesDeg k n m γ Θ} ⊆ F ∧
      F ≠ Set.univ := by
  refine exists_isClosed_proper_sigmaFin_of_preimage_thetaCompMap ?_
  rw [show {Ξ : SigmaFin k m | ∃ Θ : SigmaFin k n, Ξ ∈ PredClassesDeg k n m γ Θ} =
    DegReducibleClassSet k n m γ from rfl, preimage_thetaCompMap_degReducibleClassSet]
  exact exists_isClosed_proper_superset_reducible_distinctTuple_of_gt hn hnm hgt

/-- Combined proper-closed-subvariety bound on `DistinctTuple k m` and `SigmaFin k m` whenever
`2 ≤ n`, `n < m`, and `n + 1 < (n - 1) * γ`. -/
theorem exists_isClosed_proper_superset_reducible_of_gt
    {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {n m γ : ℕ}
    (hn : 2 ≤ n) (hnm : n < m) (hgt : n + 1 < (n - 1) * γ) :
    (∃ F : Set (DistinctTuple k m), IsClosed F ∧
      {a : DistinctTuple k m | ∃ B ∈ FinSubsetSet k n, ∃ P : Polynomial k,
        P.natDegree = γ ∧ Set.range a.1 = P.eval ⁻¹' B} ⊆ F ∧
      F ≠ Set.univ) ∧
    (∃ F' : Set (SigmaFin k m), IsClosed F' ∧
      {Ξ : SigmaFin k m | ∃ Θ : SigmaFin k n, Ξ ∈ PredClassesDeg k n m γ Θ} ⊆ F' ∧
      F' ≠ Set.univ) :=
  ⟨exists_isClosed_proper_superset_reducible_distinctTuple_of_gt hn hnm hgt,
    exists_isClosed_proper_superset_reducible_sigmaFin_of_gt hn hnm hgt⟩

/-- Exact characterization of the pairs `(n, γ)` with `2 ≤ n` and `2 ≤ γ` for which the strict
dimension bound `n + 1 < (n - 1) * γ` fails: they are `(2, 2)`, `(3, 2)`, and `(2, 3)`. -/
theorem not_gt_univ_bound_iff {n γ : ℕ} (hn : 2 ≤ n) (hγ : 2 ≤ γ) :
    ¬ (n + 1 < (n - 1) * γ) ↔ (n = 2 ∧ γ = 2) ∨ (n = 3 ∧ γ = 2) ∨ (n = 2 ∧ γ = 3) := by
  refine ⟨fun hnot ↦ ?_, fun hcases ↦ by rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    <;> omega⟩
  have hle : (n - 1) * γ ≤ n + 1 := Nat.le_of_not_lt hnot
  have hn_lt4 : n < 4 := by
    by_contra hn4
    have hmul : (n - 1) * 2 ≤ (n - 1) * γ := Nat.mul_le_mul_left (n - 1) hγ
    omega
  have hn23 : n = 2 ∨ n = 3 := by omega
  rcases hn23 with rfl | rfl
  · have hγ_le : γ ≤ 3 := by simpa using hle
    have hγ23 : γ = 2 ∨ γ = 3 := by omega
    rcases hγ23 with rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · have hγ_le : 2 * γ ≤ 4 := by simpa using hle
    have hγ2 : γ = 2 := by omega
    subst hγ2
    exact Or.inr (Or.inl ⟨rfl, rfl⟩)

/-- Arithmetic classification of the three exceptional pairs `(n, γ) ∈ {(2, 2), (3, 2), (2, 3)}`
when `2 ≤ n`, `2 ≤ γ`, and `¬ (n + 1 < (n - 1) * γ)`. -/
theorem le_of_not_gt_univ_bound {n γ : ℕ} (hn : 2 ≤ n) (hγ : 2 ≤ γ)
    (hnot : ¬ (n + 1 < (n - 1) * γ)) :
    (n = 2 ∧ γ = 2) ∨ (n = 3 ∧ γ = 2) ∨ (n = 2 ∧ γ = 3) :=
  (not_gt_univ_bound_iff hn hγ).mp hnot

end JacobianDimensionAndBound

end Papers.arxiv_2301_12771
