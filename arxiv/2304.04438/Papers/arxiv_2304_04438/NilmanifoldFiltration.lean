module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlotte Deconinck, Karel Dekimpe,
   "Nielsen numbers of affine n-valued maps on nilmanifolds", arXiv:2304.04438,
   https://arxiv.org/abs/2304.04438. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04438.NilmanifoldMalcev

import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Lie Algebra Lower Central Filtration, Induced Block Matrices, and Theorem 3.2

Formalizes Section 3.4 (`main.tex`, lines 314–381) of Charlotte
Deconinck and Karel Dekimpe, *Nielsen numbers of affine $n$-valued maps on nilmanifolds*
(`arXiv:2304.04438v1`):

1. Lower central filtration $\gamma_i(\mathfrak{g})$ and $\exp(\gamma_i(\mathfrak{g})) =
   \gamma_i(G)$.
2. Induced block matrices $M_i$ on $\gamma_i(G) / \gamma_{i+1}(G) \cong \mathbb{R}^{k_i}$ and
   inner-automorphism triviality ($M_i = I_{k_i}$ for conjugation).
3. **Theorem 3.2** (`thm_lieAlgebra_malcev_poly`): polynomial coordinate conversions $r_i, s_i$
   between $\exp/\log$ and Mal'cev coordinates, and block-triangular polynomial/linear expressions
   for endomorphisms $\varphi$ and differentials $\varphi_*$.
-/

@[expose] public section

open Filter Function Manifold Set TopologicalSpace Topology
open scoped ContDiff Manifold Pointwise commutatorElement

namespace Papers.arxiv_2304_04438

section LieAlgebraFiltrationAndTheorem32

/-- Lower central series $\gamma_i(\mathfrak{g})$ of the Lie algebra $\mathfrak{g}$ of $G$. -/
noncomputable abbrev lieAlgebraLCS (d : ℕ) (G : Type*) [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G] (i : ℕ) :
    LieIdeal ℝ (LeftInvariantDerivation (𝓡 d) G) :=
  LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation (𝓡 d) G) i

theorem lieExp_lieAlgebraLCS_eq_groupLCS (d : ℕ) (G : Type*) [Group G] [TopologicalSpace G]
    [T2Space G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [LieGroup (𝓡 d) ∞ G] [SimplyConnectedSpace G] [Group.IsNilpotent G]
    (i : ℕ) : lieExp (I := 𝓡 d) '' (lieAlgebraLCS d G i : Set _) = (lcsGroup G i : Set G) :=
  ((PaperLib.LieGroup.nilpotent_lieExp_diffeomorph d G).2 i).symm

variable {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
  [SecondCountableTopology G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
  [LieGroup (𝓡 d) ∞ G] [ConnectedSpace G] [SimplyConnectedSpace G] [Group.IsNilpotent G]
  {N : Subgroup G} (B : AdaptedMalcevData d G N)

/-- Block matrix $M_i \in \mathbb{R}^{k_i \times k_i}$ induced by $\varphi_*$ on
$\gamma_i(\mathfrak{g})/\gamma_{i+1}(\mathfrak{g})$ (and $\varphi$ on
$\gamma_i(G)/\gamma_{i+1}(G)$). -/
noncomputable def AdaptedMalcevData.inducedBlockMatrix (φ : G →* G) (hφ : Continuous φ)
    (i : ℕ) : Matrix (B.blockIdx i) (B.blockIdx i) ℝ :=
  fun r a ↦ B.basis.repr (LieGroup.differentialEnd φ hφ (B.basis a.1)) r.1

theorem AdaptedMalcevData.inducedBlockMatrix_apply (φ : G →* G) (hφ : Continuous φ)
    (i : ℕ) (r a : B.blockIdx i) :
    B.inducedBlockMatrix φ hφ i r a =
      B.basis.repr (LieGroup.differentialEnd φ hφ (B.basis a.1)) r.1 := rfl

/-- Canonical isomorphism $\gamma_i(G)/\gamma_{i+1}(G) \cong \mathbb{R}^{k_i}$. -/
noncomputable def AdaptedMalcevData.lcsGroupFactorEquiv {i : ℕ} (hi : 1 ≤ i) :
    (↥(lcsGroup G i) ⧸ (lcsGroup G (i + 1)).subgroupOf (lcsGroup G i)) ≃*
      Multiplicative (B.blockIdx i → ℝ) := by
  let _ : (lcsGroup G (i + 1)).Normal := Group.instNormalLowerCentralFiltration (i + 1)
  let f : ↥(lcsGroup G i) →* Multiplicative (B.blockIdx i → ℝ) :=
    { toFun := fun x ↦ Multiplicative.ofAdd fun r ↦ B.coordPsi x.1 r.1
      map_one' := Multiplicative.toAdd.injective (funext fun r ↦ by
        rw [Subgroup.coe_one, ← QuotientGroup.malcevCoordInv_zero B.basis,
          B.coordPsi_malcevCoordInv]; rfl)
      map_mul' := fun x y ↦ Multiplicative.toAdd.injective (funext fun r ↦
        B.coordPsi_mul_of_mem_lcs hi x.2 y.2 r) }
  have hker : f.ker = (lcsGroup G (i + 1)).subgroupOf (lcsGroup G i) := by
    ext x; simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, B.mem_lcsGroup_iff_coordPsi]
    have hx := (B.mem_lcsGroup_iff_coordPsi i x.1).mp x.2
    refine ⟨fun h r hr ↦ ?_, fun h ↦ Multiplicative.toAdd.injective (funext fun r ↦ h r.1 r.2.2)⟩
    by_cases hri : r.1 < B.cut i
    · exact hx r hri
    · exact congrFun (Multiplicative.ofAdd.injective h) ⟨r, not_lt.mp hri, hr⟩
  have hsurj : Function.Surjective f := fun v ↦ by
    let t : Fin d → ℝ := fun r ↦
      if hr : B.cut i ≤ r.1 ∧ r.1 < B.cut (i + 1) then Multiplicative.toAdd v ⟨r, hr⟩ else 0
    refine ⟨⟨QuotientGroup.malcevCoordInv B.basis t, (B.mem_lcsGroup_iff_coordPsi i _).mpr
      fun r hr ↦ by rw [B.coordPsi_malcevCoordInv]; simp [t, not_le.mpr hr]⟩,
      Multiplicative.toAdd.injective (funext fun r ↦ by
        dsimp only [f, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
        rw [B.coordPsi_malcevCoordInv]; simp [t, r.2])⟩
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hsurj)

private lemma sum_blockIdx {A : Type*} [AddCommMonoid A] (i : ℕ) (f : Fin d → A) :
    ∑ a ∈ Finset.univ.filter (fun a : Fin d ↦ B.cut i ≤ a.1 ∧ a.1 < B.cut (i + 1)), f a =
      ∑ a : B.blockIdx i, f a.1 :=
  Finset.sum_subtype (Finset.univ.filter fun a : Fin d ↦ B.cut i ≤ a.1 ∧ a.1 < B.cut (i + 1))
    (fun _ ↦ by simp) f

/-- The induced action on $\gamma_i(G)/\gamma_{i+1}(G) \cong \mathbb{R}^{k_i}$ has matrix
$M_i = \mathrm{inducedBlockMatrix}(B, \varphi, i)$. -/
theorem AdaptedMalcevData.inducedBlockMatrix_eq_groupFactorMap (φ : G →* G) (hφ : Continuous φ)
    {i : ℕ} (hi : 1 ≤ i) (x : lcsGroup G i) (r : B.blockIdx i) :
    B.coordPsi (φ x.1) r.1 =
      ∑ a : B.blockIdx i, B.inducedBlockMatrix φ hφ i r a * B.coordPsi x.1 a.1 := by
  have : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) G
  have : MetrizableSpace G := metrizableSpace_of_t3_secondCountable G
  let _ : MetricSpace G := metrizableSpaceMetric G
  have hx_tr : LieGroup.truncBefore (B.cut i) (B.coordPsi x.1) = 0 := funext fun s ↦ by
    by_cases hs : s.1 < B.cut i
    · rw [LieGroup.truncBefore_apply_of_lt hs]
      exact (B.mem_lcsGroup_iff_coordPsi i x.1).mp x.2 s hs
    · exact LieGroup.truncBefore_apply_of_le (not_lt.mp hs) _
  have h0_end : LieGroup.endomorphismMalcevCoord B.basis φ hφ (0 : Fin d → ℝ) = 0 :=
    B.malcevCoordInv_bijective.1 (by
      rw [← LieGroup.map_malcevCoordInv_eq B.basis B.strict φ hφ,
        QuotientGroup.malcevCoordInv_zero B.basis, map_one])
  conv_lhs => rw [← B.malcevCoordInv_coordPsi x.1,
    LieGroup.map_malcevCoordInv_eq B.basis B.strict φ hφ, B.coordPsi_malcevCoordInv]
  rw [LieGroup.endomorphismMalcevCoord_block_decomp B.basis B.strict φ hφ hi
    (B.cut_mono (Nat.le_succ i)) (B.adapt i) (B.adapt (i + 1)) (B.coordPsi x.1) r.2.1 r.2.2,
    hx_tr, h0_end, Pi.zero_apply, add_zero]
  exact sum_blockIdx B i _

theorem AdaptedMalcevData.inducedBlockMatrix_eq_lcsIsoFactorMap (φ : G →* G) (hφ : Continuous φ)
    {i : ℕ} (hi : 1 ≤ i) (x : lcsIso N i) (r : B.blockIdx i) :
    B.coordPsi (φ x.1) r.1 =
      ∑ a : B.blockIdx i, B.inducedBlockMatrix φ hφ i r a * (B.isMalcevBasis.coords x a.1 : ℝ) := by
  have hxG : x.1.1 ∈ lcsGroup G i := by
    have hmem : x.1.1 ∈ N ⊓ lcsGroup G i := by
      rw [← B.isolator_eq i]; exact Subgroup.mem_map_of_mem N.subtype x.2
    exact hmem.2
  simpa [B.coords_eq_coordPsi x.1] using
    B.inducedBlockMatrix_eq_groupFactorMap φ hφ hi ⟨x.1.1, hxG⟩ r

theorem AdaptedMalcevData.inducedBlockMatrix_conj_eq_one (g : G) (i : ℕ)
    (hconj : Continuous ((MulAut.conj g).toMonoidHom : G → G)) :
    B.inducedBlockMatrix (MulAut.conj g).toMonoidHom hconj i = 1 := by
  ext r a
  have hmem : B.basis a.1 ∈ lieAlgebraLCS d G i := by
    rw [← LieSubmodule.mem_toSubmodule, B.adapt i]
    exact QuotientGroup.basis_mem_malcevTailSpan B.basis a.2.1
  have hsub := LieGroup.differentialEnd_conj_sub_mem_lowerCentralFiltration g hconj i hmem
  rw [← LieSubmodule.mem_toSubmodule, B.adapt (i + 1),
    LieGroup.mem_malcevTailSpan_iff_repr] at hsub
  have h0 := hsub r.1 r.2.2
  rw [map_sub, Finsupp.sub_apply, sub_eq_zero] at h0
  rw [inducedBlockMatrix, h0, B.basis.repr_self, Finsupp.single_apply, Matrix.one_apply]
  by_cases h : r = a
  · subst h; simp
  · simp [h, show a.1 ≠ r.1 from fun h1 ↦ h (Subtype.ext h1.symm)]

/-- **Theorem 3.2 (`\label{veel veeltermen}`)**: Lie-algebra filtration basis, polynomial
$\exp/\log$ coordinate changes $r_i, s_i$, and block-triangular matrix/polynomial form of
$\varphi$ and $\varphi_*$. -/
theorem thm_lieAlgebra_malcev_poly :
    (∀ i : ℕ, (lieAlgebraLCS d G i).toSubmodule = QuotientGroup.malcevTailSpan B.basis (B.cut i)) ∧
    (∀ (i : ℕ), 1 ≤ i → ∃ rPoly : B.blockIdx i → MvPolynomial (Fin (B.cut i)) ℝ,
      ∀ (x : Fin d → ℝ) (r : B.blockIdx i),
        B.coordPsi (lieExp (I := 𝓡 d) (∑ a : Fin d, x a • B.lieGen a)) r.1 =
          x r.1 + MvPolynomial.eval
            (fun a : Fin (B.cut i) ↦ x ⟨a.1, lt_of_lt_of_le a.2 (B.cut_le i)⟩) (rPoly r)) ∧
    (∀ (i : ℕ), 1 ≤ i → ∃ sPoly : B.blockIdx i → MvPolynomial (Fin (B.cut i)) ℝ,
      ∀ (x : Fin d → ℝ) (r : B.blockIdx i),
        B.basis.repr (lieLog d G (QuotientGroup.malcevCoordInv B.basis x)) r.1 =
          x r.1 + MvPolynomial.eval
            (fun a : Fin (B.cut i) ↦ x ⟨a.1, lt_of_lt_of_le a.2 (B.cut_le i)⟩) (sPoly r)) ∧
    (∀ (φ : G →* G) (hφ : Continuous φ) (i : ℕ), 1 ≤ i →
      (∃ P : B.blockIdx i → MvPolynomial (Fin (B.cut i)) ℝ,
        ∀ (x : Fin d → ℝ) (r : B.blockIdx i),
          B.coordPsi (φ (QuotientGroup.malcevCoordInv B.basis x)) r.1 =
            (∑ a : B.blockIdx i, B.inducedBlockMatrix φ hφ i r a * x a.1) +
              MvPolynomial.eval
                (fun a : Fin (B.cut i) ↦ x ⟨a.1, lt_of_lt_of_le a.2 (B.cut_le i)⟩) (P r)) ∧
      (∃ P' : (Fin (B.cut i) → ℝ) →ₗ[ℝ] (B.blockIdx i → ℝ),
        ∀ (x : Fin d → ℝ) (r : B.blockIdx i),
          B.basis.repr (LieGroup.differentialEnd φ hφ (∑ a : Fin d, x a • B.lieGen a)) r.1 =
            (∑ a : B.blockIdx i, B.inducedBlockMatrix φ hφ i r a * x a.1) +
              P' (fun a : Fin (B.cut i) ↦ x ⟨a.1, lt_of_lt_of_le a.2 (B.cut_le i)⟩) r)) := by
  have : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) G
  have : MetrizableSpace G := metrizableSpace_of_t3_secondCountable G
  let _ : MetricSpace G := metrizableSpaceMetric G
  let c := QuotientGroup.malcevStructConst B.basis
  refine ⟨B.adapt, fun i hi ↦ ?_, fun i hi ↦ ?_, fun φ hφ i hi ↦ ?_⟩
  · let ι : Fin d → MvPolynomial (Fin (B.cut i)) ℝ := fun a ↦
      if h : a.1 < B.cut i then MvPolynomial.X ⟨a.1, h⟩ else 0
    refine ⟨fun r ↦ QuotientGroup.expToMalcev c ι r.1, fun x r ↦ ?_⟩
    rw [show lieExp (I := 𝓡 d) (∑ a : Fin d, x a • B.lieGen a) =
        QuotientGroup.malcevCoordInv B.basis (QuotientGroup.expToMalcev c x) by
      rw [QuotientGroup.lieExp_malcevToExp B.basis B.strict,
        QuotientGroup.malcevToExp_expToMalcev B.strict]; rfl,
      B.coordPsi_malcevCoordInv, B.expToMalcev_block_rem hi x r.2.1 r.2.2]; congr 1
    let ev := MvPolynomial.aeval (R := ℝ) (fun a : Fin (B.cut i) ↦
      x ⟨a.1, lt_of_lt_of_le a.2 (B.cut_le i)⟩)
    have hm := QuotientGroup.map_expToMalcev ev B.strict ι r.1
    rw [show (ev ∘ ι) = LieGroup.truncBefore (B.cut i) x from funext fun a ↦ by
      by_cases ha : a.1 < B.cut i
      · rw [LieGroup.truncBefore_apply_of_lt ha]; simp [ev, ι, ha]
      · rw [LieGroup.truncBefore_apply_of_le (not_lt.mp ha)]; simp [ev, ι, ha]] at hm
    exact hm.symm
  · let ι : Fin d → MvPolynomial (Fin (B.cut i)) ℝ := fun a ↦
      if h : a.1 < B.cut i then MvPolynomial.X ⟨a.1, h⟩ else 0
    refine ⟨fun r ↦ QuotientGroup.malcevToExp c ι r.1, fun x r ↦ ?_⟩
    have hlog : lieLog d G (QuotientGroup.malcevCoordInv B.basis x) =
        ∑ a : Fin d, QuotientGroup.malcevToExp c x a • B.basis a := by
      rw [QuotientGroup.lieExp_malcevToExp B.basis B.strict, lieLog_lieExp]
    have hrepr : B.basis.repr (lieLog d G (QuotientGroup.malcevCoordInv B.basis x)) r.1 =
        QuotientGroup.malcevToExp c x r.1 := by
      rw [hlog, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      simp [map_smul, B.basis.repr_self, Finsupp.single_apply]
    rw [hrepr, B.malcevToExp_block_rem hi x r.2.1 r.2.2]; congr 1
    let ev := MvPolynomial.aeval (R := ℝ) (fun a : Fin (B.cut i) ↦
      x ⟨a.1, lt_of_lt_of_le a.2 (B.cut_le i)⟩)
    have hm := QuotientGroup.map_malcevToExp ev B.strict ι r.1
    rw [show (ev ∘ ι) = LieGroup.truncBefore (B.cut i) x from funext fun a ↦ by
      by_cases ha : a.1 < B.cut i
      · rw [LieGroup.truncBefore_apply_of_lt ha]; simp [ev, ι, ha]
      · rw [LieGroup.truncBefore_apply_of_le (not_lt.mp ha)]; simp [ev, ι, ha]] at hm
    exact hm.symm
  · obtain ⟨P_all, hP_all⟩ := LieGroup.exists_mvPolynomial_endomorphismMalcevCoord_block
      B.basis B.strict φ hφ hi (B.cut_mono (Nat.le_succ i)) (B.adapt i) (B.adapt (i + 1))
    let ι : Fin d → MvPolynomial (Fin (B.cut i)) ℝ := fun a ↦
      if h : a.1 < B.cut i then MvPolynomial.X ⟨a.1, h⟩ else 0
    refine ⟨⟨fun r ↦ MvPolynomial.bind₁ ι (P_all r.1), fun x r ↦ ?_⟩,
      ⟨{ toFun := fun v r ↦ ∑ a : Fin (B.cut i),
            B.basis.repr (LieGroup.differentialEnd φ hφ
              (B.basis ⟨a.1, lt_of_lt_of_le a.2 (B.cut_le i)⟩)) r.1 * v a
         map_add' := fun u v ↦ by ext r; simp [mul_add, Finset.sum_add_distrib]
         map_smul' := fun s v ↦ by
           ext r; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
           exact Finset.sum_congr rfl fun a _ ↦ by ring }, fun x r ↦ ?_⟩⟩
    · rw [LieGroup.map_malcevCoordInv_eq B.basis B.strict φ hφ, B.coordPsi_malcevCoordInv,
        hP_all x r.2.1 r.2.2, sum_blockIdx B i]
      congr 1; simp only [MvPolynomial.eval, MvPolynomial.eval₂Hom_bind₁]
      refine congrArg (MvPolynomial.eval · (P_all r.1)) (funext fun a ↦ ?_)
      by_cases ha : a.1 < B.cut i
      · rw [LieGroup.truncBefore_apply_of_lt ha]; simp [ι, ha]
      · rw [LieGroup.truncBefore_apply_of_le (not_lt.mp ha)]; simp [ι, ha]
    · have hlin :
          B.basis.repr (LieGroup.differentialEnd φ hφ (∑ a : Fin d, x a • B.lieGen a)) r.1 =
            ∑ a : Fin d, B.basis.repr (LieGroup.differentialEnd φ hφ (B.basis a)) r.1 * x a := by
        rw [map_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun a _ ↦ by
          simp only [B.lieGen_def, map_smul, Finsupp.coe_smul, Pi.smul_apply,
            smul_eq_mul, mul_comm]
      rw [hlin, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin d ↦ a.1 < B.cut i)]
      have hhi : (∑ a ∈ Finset.univ.filter (fun a : Fin d ↦ ¬ a.1 < B.cut i),
          B.basis.repr (LieGroup.differentialEnd φ hφ (B.basis a)) r.1 * x a) =
          ∑ a : B.blockIdx i, B.inducedBlockMatrix φ hφ i r a * x a.1 := by
        rw [← Finset.sum_filter_add_sum_filter_not
          (Finset.univ.filter fun a : Fin d ↦ ¬ a.1 < B.cut i)
          (fun a : Fin d ↦ a.1 < B.cut (i + 1))]
        have hzero : (∑ a ∈ (Finset.univ.filter fun a : Fin d ↦ ¬ a.1 < B.cut i).filter
            (fun a : Fin d ↦ ¬ a.1 < B.cut (i + 1)),
            B.basis.repr (LieGroup.differentialEnd φ hφ (B.basis a)) r.1 * x a) = 0 :=
          Finset.sum_eq_zero fun a ha ↦ by
            rw [LieGroup.differentialEnd_repr_eq_zero_of_lt B.basis φ hφ (B.adapt (i + 1))
              (not_lt.mp (Finset.mem_filter.mp ha).2) r.2.2, zero_mul]
        rw [hzero, add_zero, show (Finset.univ.filter fun a : Fin d ↦ ¬ a.1 < B.cut i).filter
          (fun a : Fin d ↦ a.1 < B.cut (i + 1)) =
          Finset.univ.filter (fun a : Fin d ↦ B.cut i ≤ a.1 ∧ a.1 < B.cut (i + 1)) from
            Finset.ext fun a ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt],
          sum_blockIdx B i]; rfl
      have hlo : (∑ a ∈ Finset.univ.filter (fun a : Fin d ↦ a.1 < B.cut i),
          B.basis.repr (LieGroup.differentialEnd φ hφ (B.basis a)) r.1 * x a) =
          ∑ a : Fin (B.cut i), B.basis.repr (LieGroup.differentialEnd φ hφ
            (B.basis ⟨a.1, lt_of_lt_of_le a.2 (B.cut_le i)⟩)) r.1 *
              x ⟨a.1, lt_of_lt_of_le a.2 (B.cut_le i)⟩ := by
        rw [Finset.sum_subtype _ (p := fun a : Fin d ↦ a.1 < B.cut i) (fun _ ↦ by simp)]
        refine Finset.sum_bij (fun a _ ↦ ⟨a.1.1, a.2⟩) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Subtype.ext (Fin.ext (by simpa using congrArg Fin.val h)))
          (fun b _ ↦ ⟨⟨⟨b.1, lt_of_lt_of_le b.2 (B.cut_le i)⟩, b.2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hlo, hhi]; dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; ring

end LieAlgebraFiltrationAndTheorem32

end Papers.arxiv_2304_04438
