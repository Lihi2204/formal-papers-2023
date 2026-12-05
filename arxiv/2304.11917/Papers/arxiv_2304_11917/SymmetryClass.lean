module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyyed Sadegh Gholami, Yousef Zamani,
   "Generalized Cartesian Symmetry Classes", arXiv:2304.11917, https://arxiv.org/abs/2304.11917.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11917.OrbitDecomposition
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Irreducible

/-!
# Generalized Cartesian Symmetry Classes: Bases and Dimensions

This module formalizes the dimension formula for generalized cyclic subspaces, the basis and
dimension of the generalized Cartesian symmetry class $V^{\mathfrak{X}}(G)$, and the orthogonal
basis theorem for 1-dimensional unitary representations (`o.b.-representations`) from
`arXiv:2304.11917`.

## Main declarations

* `Papers.arxiv_2304_11917.charInnerSubgroup`: the subgroup character inner product
  $[\chi_1, \chi_2]_H = \frac{1}{|H|} \sum_{h \in H} \chi_1(h) \overline{\chi_2(h)}$.
* `Papers.arxiv_2304_11917.finrank_cyclicSubspace_eq`: the dimension formula
  $\dim V_{ij}^{\mathfrak{X}}(G) = [\chi|_{G_j}, 1_{G_j}]$.
* `Papers.arxiv_2304_11917.symmClassBasisIndices` and
  `Papers.arxiv_2304_11917.symmClassBasis`: construction of the basis indexed by
  $\hat{\mathcal{D}}$ for $V^{\mathfrak{X}}(G)$.
* `Papers.arxiv_2304_11917.finrank_symmClass_eq_finrank_mul_card` and
  `Papers.arxiv_2304_11917.finrank_symmClass_eq_sum`: the dimension formulas
  $\dim V^{\mathfrak{X}}(G) = (\dim V)|\hat{\mathcal{D}}| =
  n \sum_{j \in \bar{\mathcal{D}}} [\chi|_{G_j}, 1_{G_j}]$.
* `Papers.arxiv_2304_11917.IsOBRepresentation`,
  `Papers.arxiv_2304_11917.finrank_cyclicSubspace_eq_one_of_finrank_eq_one`,
  `Papers.arxiv_2304_11917.symmClassOrthogonalBasisOfFinrankEqOne`, and
  `Papers.arxiv_2304_11917.isOBRepresentation_of_finrank_eq_one`: o.b.-representations and
  orthogonal bases of standard symmetrized vectors for 1-dimensional unitary representations.

## Source correspondence

* `main.tex` (`arXiv:2304.11917`), Section 2:
  dimension theorem for $V_{ij}^{\mathfrak{X}}(G)$, construction of $\hat{\mathcal{D}}$,
  dimension formulas for $V^{\mathfrak{X}}(G)$, and orthogonal basis property of linear
  (1-dimensional) representations (`o.b.-representations`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct ComplexConjugate BigOperators

namespace Papers.arxiv_2304_11917

private lemma exists_ne_zero_of_isIrreducible {G : Type*} [Group G]
    {U : Type*} [AddCommGroup U] [Module ℂ U]
    (X : Representation ℂ G U) [X.IsIrreducible] : ∃ u₀ : U, u₀ ≠ 0 := by
  by_contra hnone
  push Not at hnone
  have hbot_eq_top : (⊥ : Subrepresentation X) = ⊤ := by
    ext u
    simp [hnone u]
  exact bot_ne_top hbot_eq_top

/-! ### Dimension of generalized cyclic subspaces -/

section DimensionAndBasis

variable {m n : ℕ} {G : Subgroup (Equiv.Perm (Fin m))}
variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The inner product
$[\chi_1, \chi_2]_H = \frac{1}{|H|} \sum_{h \in H} \chi_1(h) \overline{\chi_2(h)}$
of two class functions restricted to a subgroup $H \le G$. -/
noncomputable def charInnerSubgroup (H : Subgroup G) (χ₁ χ₂ : G → ℂ) : ℂ :=
  (1 / (Nat.card H : ℂ)) * ∑ h ∈ subgroupFinset H, χ₁ h * star (χ₂ h)

theorem charInnerSubgroup_def (H : Subgroup G) (χ₁ χ₂ : G → ℂ) :
    charInnerSubgroup H χ₁ χ₂ =
      (1 / (Nat.card H : ℂ)) * ∑ h ∈ subgroupFinset H, χ₁ h * star (χ₂ h) :=
  rfl

@[simp]
theorem charInnerSubgroup_one_right (H : Subgroup G) (χ : G → ℂ) :
    charInnerSubgroup H χ 1 =
      (1 / (Nat.card H : ℂ)) * ∑ h ∈ subgroupFinset H, χ h := by
  simp [charInnerSubgroup_def]

private def orbitAmbientSubspace (G : Subgroup (Equiv.Perm (Fin m)))
    (e : OrthonormalBasis (Fin n) ℂ V) (i : Fin n) (j : Fin m) :
    Submodule ℂ (U ⊗[ℂ] PiLp 2 (fun _ : Fin m => V)) :=
  Submodule.span ℂ
    { z | ∃ (w : U) (s : Fin m), s ∈ MulAction.orbit G j ∧ z = w ⊗ₜ[ℂ] stdCartVec e i s }

private lemma cartesianSymmetrizer_mem_cyclicSubspace_of_orbitAmbient
    (X : Representation ℂ G U) (e : OrthonormalBasis (Fin n) ℂ V) (i : Fin n) (j : Fin m)
    {z : U ⊗[ℂ] PiLp 2 (fun _ : Fin m => V)}
    (hz : z ∈ orbitAmbientSubspace G e i j) :
    cartesianSymmetrizer X V z ∈ cyclicSubspace X e i j := by
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, s, hs, rfl⟩ := hy
    obtain ⟨τ, hτ⟩ := hs
    have hτ' : (τ : Equiv.Perm (Fin m)) j = s := hτ
    subst hτ'
    have hcomm :
        cartesianSymmetrizer X V (w ⊗ₜ[ℂ] stdCartVec e i ((τ : Equiv.Perm (Fin m)) j)) =
          cartesianSymmetrizer X V (X τ⁻¹ w ⊗ₜ[ℂ] stdCartVec e i j) := by
      rw [← cartesianPerm_stdCartVec, cartesianSymmetrizer_tmul_cartesianPerm]
    rw [hcomm]
    exact cartesianSymmetrizer_tmul_stdCartVec_mem_cyclicSubspace X e (X τ⁻¹ w) i j
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [map_smul]
    exact Submodule.smul_mem _ c hx

private lemma trace_eq_sum_inner {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : OrthonormalBasis ι ℂ E) (T : E →ₗ[ℂ] E) :
    LinearMap.trace ℂ E T = ∑ i, ⟪b i, T (b i)⟫_ℂ := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, b.coe_toBasis]

/-- Dimension formula comparing $\dim V_{ij}^{\mathfrak{X}}(G)$ with $\mathrm{rank}(T_j)$. -/
theorem finrank_cyclicSubspace_eq_stabilizerProj [FiniteDimensional ℂ U]
    (X : Representation ℂ G U) (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    (e : OrthonormalBasis (Fin n) ℂ V) (i : Fin n) (j : Fin m) :
    Module.finrank ℂ (cyclicSubspace X e i j) =
      Module.finrank ℂ (LinearMap.range (stabilizerProj X j)) := by
  classical
  let W := orbitAmbientSubspace (U := U) G e i j
  have hle : cyclicSubspace X e i j ≤ W := by
    rw [cyclicSubspace_def, Submodule.span_le]
    rintro z ⟨w, rfl⟩
    dsimp only
    rw [cartesianSymmetrizer_tmul]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun σ _ => ?_)
    rw [cartesianPerm_stdCartVec]
    exact Submodule.subset_span ⟨X σ w, (σ : Equiv.Perm (Fin m)) j, ⟨σ, rfl⟩, rfl⟩
  have hinv : ∀ z ∈ W, cartesianSymmetrizer X V z ∈ W := fun z hz =>
    hle (cartesianSymmetrizer_mem_cyclicSubspace_of_orbitAmbient X e i j hz)
  let CW : W →ₗ[ℂ] W := (cartesianSymmetrizer X V).restrict hinv
  have hidemW : IsIdempotentElem CW := by
    ext ⟨z, hz⟩
    have hidem := LinearMap.congr_fun
      (isSymmetricProjection_cartesianSymmetrizer X hX V).isIdempotentElem z
    simpa [CW, mul_apply_eq_comp] using hidem
  have hrangeW : LinearMap.range CW = (cyclicSubspace X e i j).comap W.subtype := by
    ext ⟨z, hz⟩
    simp only [LinearMap.mem_range, Submodule.mem_comap, Submodule.coe_subtype, Subtype.ext_iff]
    constructor
    · rintro ⟨⟨w, hw⟩, heq⟩
      have hcw : (CW ⟨w, hw⟩ : U ⊗[ℂ] PiLp 2 (fun _ : Fin m => V)) =
          cartesianSymmetrizer X V w :=
        rfl
      rw [hcw] at heq
      rw [← heq]
      exact cartesianSymmetrizer_mem_cyclicSubspace_of_orbitAmbient X e i j hw
    · intro hzC
      refine ⟨⟨z, hz⟩, ?_⟩
      exact cartesianSymmetrizer_eq_self_of_mem X hX V (cyclicSubspace_le_symmClass X e i j hzC)
  let u := stdOrthonormalBasis ℂ U
  let Oj : Finset (Fin m) := (Set.toFinite (MulAction.orbit G j)).toFinset
  let bfun : Fin (Module.finrank ℂ U) × Oj → W := fun p =>
    ⟨u p.1 ⊗ₜ[ℂ] stdCartVec e i p.2.1,
      Submodule.subset_span ⟨u p.1, p.2.1, (Set.Finite.mem_toFinset _).mp p.2.2, rfl⟩⟩
  have hon : Orthonormal ℂ bfun := by
    rw [orthonormal_iff_ite]
    rintro ⟨k, s, hs⟩ ⟨l, t, ht⟩
    change ⟪u k ⊗ₜ[ℂ] stdCartVec e i s, u l ⊗ₜ[ℂ] stdCartVec e i t⟫_ℂ = _
    rw [TensorProduct.inner_tmul, u.inner_eq_ite, inner_stdCartVec]
    by_cases hkl : k = l <;> by_cases hst : s = t
    · have hst' : (⟨s, hs⟩ : Oj) = ⟨t, ht⟩ := Subtype.ext hst
      simp [hkl, hst]
    · have hst' : (⟨s, hs⟩ : Oj) ≠ ⟨t, ht⟩ := fun h => hst (congrArg Subtype.val h)
      simp [hkl, hst, hst']
    · have hst' :
          (⟨k, ⟨s, hs⟩⟩ : Fin (Module.finrank ℂ U) × Oj) ≠ ⟨l, ⟨t, ht⟩⟩ :=
        fun h => hkl (congrArg Prod.fst h)
      simp [hkl, hst']
    · have hst' :
          (⟨k, ⟨s, hs⟩⟩ : Fin (Module.finrank ℂ U) × Oj) ≠ ⟨l, ⟨t, ht⟩⟩ :=
        fun h => hkl (congrArg Prod.fst h)
      simp [hkl, hst']
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range bfun) := by
    rintro ⟨z, hz⟩ -
    have hzw : z ∈ Submodule.span ℂ
        (Set.range fun p : Fin (Module.finrank ℂ U) × Oj =>
          u p.1 ⊗ₜ[ℂ] stdCartVec e i p.2.1) := by
      induction hz using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨w, s, hs, rfl⟩ := hy
        have hsO : s ∈ Oj := (Set.Finite.mem_toFinset _).mpr hs
        have hw : w = ∑ k : Fin (Module.finrank ℂ U), ⟪u k, w⟫_ℂ • u k := (u.sum_repr' w).symm
        rw [hw, TensorProduct.sum_tmul]
        refine Submodule.sum_mem _ fun k _ => ?_
        rw [← TensorProduct.smul_tmul']
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(k, ⟨s, hsO⟩), rfl⟩)
      | zero => simp
      | add x y _ _ hx hy =>
        exact Submodule.add_mem _ hx hy
      | smul c x _ hx =>
        exact Submodule.smul_mem _ c hx
    have hrange_eq :
        (Set.range fun p : Fin (Module.finrank ℂ U) × Oj =>
          (bfun p : U ⊗[ℂ] PiLp 2 (fun _ : Fin m => V))) =
          Set.range fun p : Fin (Module.finrank ℂ U) × Oj =>
            u p.1 ⊗ₜ[ℂ] stdCartVec e i p.2.1 := by
      ext x
      simp [bfun]
    have hmap_sub :
        (Submodule.span ℂ (Set.range bfun)).map W.subtype =
          Submodule.span ℂ (Set.range fun p : Fin (Module.finrank ℂ U) × Oj =>
            (bfun p : U ⊗[ℂ] PiLp 2 (fun _ : Fin m => V))) := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [hrange_eq] at hmap_sub
    have hzmem : (⟨z, hz⟩ : W).1 ∈ (Submodule.span ℂ (Set.range bfun)).map W.subtype := by
      rw [hmap_sub]
      exact hzw
    obtain ⟨⟨z', hz'⟩, hz'span, heq⟩ := hzmem
    have heq' : (⟨z', hz'⟩ : W) = ⟨z, hz⟩ := Subtype.ext heq
    rwa [← heq']
  let b : OrthonormalBasis (Fin (Module.finrank ℂ U) × Oj) ℂ W := OrthonormalBasis.mk hon hsp
  have hfinW : Module.Finite ℂ W := Module.Finite.of_basis b.toBasis
  have hfin_eq : Module.finrank ℂ (cyclicSubspace X e i j) =
      Module.finrank ℂ (LinearMap.range CW) := by
    rw [hrangeW]
    exact (Submodule.comapSubtypeEquivOfLe hle).finrank_eq.symm
  have hprojW := (LinearMap.isProj_range_iff_isIdempotentElem CW).mpr hidemW
  have htraceW : (Module.finrank ℂ (cyclicSubspace X e i j) : ℂ) = LinearMap.trace ℂ W CW := by
    rw [hfin_eq, hprojW.trace]
  have htrace_calc : LinearMap.trace ℂ W CW =
      (1 / (Nat.card (MulAction.stabilizer G j) : ℂ)) *
        ∑ σ ∈ subgroupFinset (MulAction.stabilizer G j), X.character σ := by
    rw [trace_eq_sum_inner b CW]
    simp_rw [b, OrthonormalBasis.coe_mk]
    have hterm : ∀ p : Fin (Module.finrank ℂ U) × Oj,
        ⟪bfun p, CW (bfun p)⟫_ℂ =
          (1 / (Nat.card G : ℂ)) *
            ∑ σ ∈ subgroupFinset (MulAction.stabilizer G p.2.1), ⟪u p.1, X σ (u p.1)⟫_ℂ := by
      rintro ⟨k, s, hs⟩
      change ⟪u k ⊗ₜ[ℂ] stdCartVec e i s,
        cartesianSymmetrizer X V (u k ⊗ₜ[ℂ] stdCartVec e i s)⟫_ℂ = _
      rw [cartesianSymmetrizer_tmul, inner_smul_right, inner_sum]
      congr 1
      have hinner : ∀ σ : G,
          ⟪u k ⊗ₜ[ℂ] stdCartVec e i s,
            X σ (u k) ⊗ₜ[ℂ] cartesianPerm V m (σ : Equiv.Perm (Fin m)) (stdCartVec e i s)⟫_ℂ =
            if σ ∈ MulAction.stabilizer G s then ⟪u k, X σ (u k)⟫_ℂ else 0 := by
        intro σ
        rw [TensorProduct.inner_tmul, cartesianPerm_stdCartVec, inner_stdCartVec]
        by_cases hσ : σ ∈ MulAction.stabilizer G s
        · have hσs : (σ : Equiv.Perm (Fin m)) s = s := by
            simpa [MulAction.mem_stabilizer_iff, Subgroup.smul_def, Equiv.Perm.smul_def] using hσ
          simp [hσ, hσs]
        · have hσs : (σ : Equiv.Perm (Fin m)) s ≠ s := by
            simpa [MulAction.mem_stabilizer_iff, Subgroup.smul_def, Equiv.Perm.smul_def] using hσ
          simp [hσ, Ne.symm hσs]
      simp_rw [hinner, ← Finset.sum_filter]
      have hfilt : (subgroupFinset (⊤ : Subgroup G)).filter
          (fun σ : G => σ ∈ MulAction.stabilizer G s) =
          subgroupFinset (MulAction.stabilizer G s) := by
        ext σ
        simp
      rw [hfilt]
    simp_rw [hterm, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    have horbit_sum : ∀ s : Oj,
        (∑ k : Fin (Module.finrank ℂ U), (1 / (Nat.card G : ℂ)) *
          ∑ σ ∈ subgroupFinset (MulAction.stabilizer G s.1), ⟪u k, X σ (u k)⟫_ℂ) =
          (1 / (Nat.card G : ℂ)) *
            ∑ σ ∈ subgroupFinset (MulAction.stabilizer G j), X.character σ := by
      rintro ⟨s, hs⟩
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      have hchar : ∀ σ : G,
          (∑ k : Fin (Module.finrank ℂ U), ⟪u k, X σ (u k)⟫_ℂ) = X.character σ := by
        intro σ
        exact (trace_eq_sum_inner u (X σ)).symm
      simp_rw [hchar]
      have hs_orb : s ∈ MulAction.orbit G j := (Set.Finite.mem_toFinset _).mp hs
      obtain ⟨τ, rfl⟩ := hs_orb
      refine Finset.sum_nbij' (fun μ => τ⁻¹ * μ * τ) (fun ν => τ * ν * τ⁻¹)
        (fun μ hμ => ?_) (fun ν hν => ?_)
        (fun μ _ => by simp [mul_assoc]) (fun ν _ => by simp [mul_assoc]) fun μ _ => ?_
      · rw [mem_subgroupFinset, MulAction.mem_stabilizer_iff] at hμ ⊢
        rw [mul_smul, mul_smul, hμ, inv_smul_smul]
      · rw [mem_subgroupFinset, MulAction.mem_stabilizer_iff] at hν ⊢
        rw [mul_smul, mul_smul, inv_smul_smul, hν]
      · simpa [mul_assoc] using (X.char_conj μ τ⁻¹).symm
    simp_rw [horbit_sum, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    have hOj : (Oj.card : ℂ) = (Nat.card (MulAction.orbit G j) : ℂ) := by
      congr 1
      rw [Set.Finite.card_toFinset, Nat.card_eq_fintype_card]
    rw [hOj, ← mul_assoc]
    congr 1
    have horb_stab :
        (Nat.card (MulAction.orbit G j) : ℂ) * (Nat.card (MulAction.stabilizer G j) : ℂ) =
          (Nat.card G : ℂ) := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact_mod_cast MulAction.card_orbit_mul_card_stabilizer_eq_card_group G j
    have hstab_ne : (Nat.card (MulAction.stabilizer G j) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hG_ne : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    field_simp [hstab_ne, hG_ne]
    exact horb_stab
  have hfin_stab := finrank_range_stabilizerProj_eq X hX j
  have hcast : (Module.finrank ℂ (cyclicSubspace X e i j) : ℂ) =
      (Module.finrank ℂ (LinearMap.range (stabilizerProj X j)) : ℂ) := by
    rw [htraceW, htrace_calc, hfin_stab]
    rfl
  exact Nat.cast_injective hcast

/-- For a unitary representation $\mathfrak{X}$ of $G$ over finite-dimensional $U$ affording the
character $\chi$, every $i \in \{1, \dots, n\}$, and every $j \in \{1, \dots, m\}$,
$\dim V_{ij}^{\mathfrak{X}}(G) = [\chi|_{G_j}, 1_{G_j}]$. -/
theorem finrank_cyclicSubspace_eq [FiniteDimensional ℂ U]
    (X : Representation ℂ G U) (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    (e : OrthonormalBasis (Fin n) ℂ V) (i : Fin n) (j : Fin m) :
    (Module.finrank ℂ (cyclicSubspace X e i j) : ℂ) =
      charInnerSubgroup (MulAction.stabilizer G j) X.character 1 := by
  rw [finrank_cyclicSubspace_eq_stabilizerProj X hX e i j, finrank_range_stabilizerProj_eq X hX j,
    charInnerSubgroup_one_right]
  rfl

/-- Character inner product criterion for $\Omega$:
$j \in \Omega$ iff $[\chi|_{G_j}, 1_{G_j}] \neq 0$. -/
theorem mem_nonvanishingOrbitIndices_iff_charInnerSubgroup_ne_zero [FiniteDimensional ℂ U]
    (X : Representation ℂ G U) (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ) (j : Fin m) :
    j ∈ nonvanishingOrbitIndices X ↔
      charInnerSubgroup (MulAction.stabilizer G j) X.character 1 ≠ 0 := by
  have hcard : (1 / (Nat.card (MulAction.stabilizer G j) : ℂ)) ≠ 0 :=
    one_div_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [mem_nonvanishingOrbitIndices_iff_sum_char_ne_zero X hX j, charInnerSubgroup_one_right]
  exact ⟨fun h => mul_ne_zero hcard h, fun h => (mul_ne_zero_iff.mp h).2⟩

/-- The single-coordinate generalized cyclic subspace over $V = \mathbb{C}$ associated with
$j \in \{1, \dots, m\}$. -/
noncomputable def singleCoordCyclicSubspace (X : Representation ℂ G U) (j : Fin m) :
    Submodule ℂ (U ⊗[ℂ] PiLp 2 (fun _ : Fin m => ℂ)) :=
  Submodule.span ℂ
    (Set.range fun w : U => cartesianSymmetrizer X ℂ (w ⊗ₜ[ℂ] singleCoordVec (1 : ℂ) j))

theorem singleCoordCyclicSubspace_def (X : Representation ℂ G U) (j : Fin m) :
    singleCoordCyclicSubspace X j =
      Submodule.span ℂ
        (Set.range fun w : U => cartesianSymmetrizer X ℂ (w ⊗ₜ[ℂ] singleCoordVec (1 : ℂ) j)) :=
  rfl

private noncomputable def stdOneBasis : OrthonormalBasis (Fin 1) ℂ ℂ :=
  OrthonormalBasis.mk
    (v := fun _ : Fin 1 => (1 : ℂ))
    (by
      rw [orthonormal_iff_ite]
      intro i j
      fin_cases i
      fin_cases j
      simp)
    (by
      intro c _
      simp)

private lemma stdOneBasis_zero : stdOneBasis 0 = (1 : ℂ) := by
  simp [stdOneBasis]

private lemma singleCoordCyclicSubspace_eq_cyclicSubspace (X : Representation ℂ G U) (j : Fin m) :
    singleCoordCyclicSubspace X j = cyclicSubspace X stdOneBasis 0 j := by
  simp [singleCoordCyclicSubspace_def, cyclicSubspace_def, stdCartVec_def, stdOneBasis_zero]

private lemma cartesianSymmetrizer_tmul_singleCoordVec_mem (X : Representation ℂ G U)
    (w : U) {s j : Fin m} (hs : s ∈ MulAction.orbit G j) :
    cartesianSymmetrizer X ℂ (w ⊗ₜ[ℂ] singleCoordVec (1 : ℂ) s) ∈
      singleCoordCyclicSubspace X j := by
  rw [singleCoordCyclicSubspace_eq_cyclicSubspace,
    cyclicSubspace_eq_of_mem_orbit X stdOneBasis 0 hs]
  simpa [stdCartVec_def, stdOneBasis_zero] using
    cartesianSymmetrizer_tmul_stdCartVec_mem_cyclicSubspace X stdOneBasis w 0 s

private noncomputable def singleCoordTensorMap (m : ℕ)
    (e : OrthonormalBasis (Fin n) ℂ V) (i : Fin n) :
    (U ⊗[ℂ] PiLp 2 (fun _ : Fin m => ℂ)) →ₗ[ℂ] (U ⊗[ℂ] PiLp 2 (fun _ : Fin m => V)) :=
  let φV : ℂ →ₗ[ℂ] V :=
    { toFun := fun c => c • e i
      map_add' := fun a b => add_smul a b (e i)
      map_smul' := fun a b => mul_smul a b (e i) }
  let φProd : PiLp 2 (fun _ : Fin m => ℂ) →ₗ[ℂ] PiLp 2 (fun _ : Fin m => V) :=
    { toFun := fun x => WithLp.toLp 2 (fun p => φV (x p))
      map_add' := fun x y => by ext p; simp
      map_smul' := fun c x => by ext p; simp [φV, mul_smul] }
  TensorProduct.map LinearMap.id φProd

private lemma inner_singleCoordTensorMap (m : ℕ)
    (e : OrthonormalBasis (Fin n) ℂ V) (i : Fin n)
    (x y : U ⊗[ℂ] PiLp 2 (fun _ : Fin m => ℂ)) :
    ⟪singleCoordTensorMap (U := U) m e i x,
      singleCoordTensorMap (U := U) m e i y⟫_ℂ = ⟪x, y⟫_ℂ := by
  induction x using TensorProduct.inductionOn generalizing y with
  | tmul u₁ z₁ =>
    induction y using TensorProduct.inductionOn with
    | tmul u₂ z₂ =>
      simp only [singleCoordTensorMap, TensorProduct.map_tmul, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.id_apply, TensorProduct.inner_tmul, PiLp.inner_apply]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [inner_smul_left, inner_smul_right]
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [map_add, inner_add_right, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [map_add, inner_add_left, hx₁ y, hx₂ y]

private lemma singleCoordTensorMap_injective (m : ℕ)
    (e : OrthonormalBasis (Fin n) ℂ V) (i : Fin n) :
    Function.Injective (singleCoordTensorMap m (U := U) e i) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hinner :
      ⟪singleCoordTensorMap (U := U) m e i x, singleCoordTensorMap (U := U) m e i x⟫_ℂ = 0 := by
    rw [hx, inner_zero_left]
  rw [inner_singleCoordTensorMap] at hinner
  exact inner_self_eq_zero.mp hinner

private lemma singleCoordTensorMap_tmul (m : ℕ)
    (e : OrthonormalBasis (Fin n) ℂ V) (i : Fin n) (w : U) (s : Fin m) :
    singleCoordTensorMap m e i (w ⊗ₜ[ℂ] singleCoordVec (1 : ℂ) s) =
      w ⊗ₜ[ℂ] stdCartVec e i s := by
  simp only [singleCoordTensorMap, TensorProduct.map_tmul, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.id_apply]
  congr 1
  ext p
  by_cases hp : p = s <;> simp [hp, stdCartVec_apply, singleCoordVec_apply]

private lemma singleCoordTensorMap_comm_symmetrizer
    (X : Representation ℂ G U) (e : OrthonormalBasis (Fin n) ℂ V)
    (i : Fin n) (w : U) (s : Fin m) :
    singleCoordTensorMap m e i (cartesianSymmetrizer X ℂ (w ⊗ₜ[ℂ] singleCoordVec (1 : ℂ) s)) =
      cartesianSymmetrizer X V (w ⊗ₜ[ℂ] stdCartVec e i s) := by
  rw [cartesianSymmetrizer_tmul, cartesianSymmetrizer_tmul, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [cartesianPerm_singleCoordVec, cartesianPerm_stdCartVec, singleCoordTensorMap_tmul]

private lemma singleCoordCyclicSubspace_map_isometry
    (X : Representation ℂ G U) (e : OrthonormalBasis (Fin n) ℂ V)
    (i : Fin n) (j : Fin m) :
    (singleCoordCyclicSubspace X j).map (singleCoordTensorMap m e i) =
      cyclicSubspace X e i j := by
  rw [singleCoordCyclicSubspace_def, cyclicSubspace_def, Submodule.map_span, ← Set.range_comp]
  congr 1
  ext x
  simp only [Set.mem_range, Function.comp_apply]
  constructor <;> rintro ⟨w, rfl⟩ <;> exact ⟨w, by
    rw [singleCoordTensorMap_comm_symmetrizer]⟩

private lemma exists_cyclicOrbitBasisFinset (X : Representation ℂ G U) [X.IsIrreducible]
    {u₀ : U} (hu₀ : u₀ ≠ 0) (j : Fin m) :
    ∃ S : Finset (Fin m),
      (∀ s ∈ S, s ∈ MulAction.orbit G j) ∧
      LinearIndependent ℂ (fun s : S =>
        cartesianSymmetrizer X ℂ (u₀ ⊗ₜ[ℂ] singleCoordVec (1 : ℂ) s.1)) ∧
      Submodule.span ℂ (Set.range fun s : S =>
        cartesianSymmetrizer X ℂ (u₀ ⊗ₜ[ℂ] singleCoordVec (1 : ℂ) s.1)) =
        singleCoordCyclicSubspace X j := by
  classical
  let f : Fin m → U ⊗[ℂ] PiLp 2 (fun _ : Fin m => ℂ) :=
    fun s => cartesianSymmetrizer X ℂ (u₀ ⊗ₜ[ℂ] singleCoordVec (1 : ℂ) s)
  let t : Set (U ⊗[ℂ] PiLp 2 (fun _ : Fin m => ℂ)) :=
    f '' MulAction.orbit G j
  let Bset : Set (U ⊗[ℂ] PiLp 2 (fun _ : Fin m => ℂ)) :=
    (linearIndepOn_empty ℂ id).extend (Set.empty_subset t)
  have hBsub : Bset ⊆ t := (linearIndepOn_empty ℂ id).extend_subset (Set.empty_subset t)
  have htfin : t.Finite := (Set.toFinite (MulAction.orbit G j)).image f
  have hBfin : Bset.Finite := htfin.subset hBsub
  let Bfin : Finset (U ⊗[ℂ] PiLp 2 (fun _ : Fin m => ℂ)) := hBfin.toFinset
  have hchoose : ∀ w : Bfin,
      Classical.choose (hBsub ((hBfin.mem_toFinset).mp w.2)) ∈ MulAction.orbit G j ∧
      f (Classical.choose (hBsub ((hBfin.mem_toFinset).mp w.2))) = w.1 :=
    fun w => Classical.choose_spec (hBsub ((hBfin.mem_toFinset).mp w.2))
  let S : Finset (Fin m) := Bfin.attach.image fun w =>
    Classical.choose (hBsub ((hBfin.mem_toFinset).mp w.2))
  have hS_orb : ∀ s ∈ S, s ∈ MulAction.orbit G j := by
    intro s hs
    rw [Finset.mem_image] at hs
    rcases hs with ⟨w, _, rfl⟩
    exact (hchoose w).1
  have hS_img : S.image f = Bfin := by
    ext x
    rw [Finset.mem_image]
    simp only [S, Finset.mem_image, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨s, ⟨w, rfl⟩, rfl⟩
      rw [(hchoose w).2]
      exact w.2
    · intro hx
      exact ⟨_, ⟨⟨x, hx⟩, rfl⟩, (hchoose ⟨x, hx⟩).2⟩
  have hfinj : Set.InjOn f (S : Set (Fin m)) := by
    intro s₁ hs₁ s₂ hs₂ hfeq
    rw [Finset.mem_coe, Finset.mem_image] at hs₁ hs₂
    rcases hs₁ with ⟨w₁, _, rfl⟩
    rcases hs₂ with ⟨w₂, _, rfl⟩
    rw [(hchoose w₁).2, (hchoose w₂).2] at hfeq
    have hw12 : w₁ = w₂ := Subtype.ext hfeq
    subst hw12
    rfl
  refine ⟨S, hS_orb, ?_, ?_⟩
  · have hindep_B : LinearIndependent ℂ (Subtype.val : Bset → _) :=
      ((linearIndepOn_empty ℂ id).linearIndepOn_extend
        (Set.empty_subset t)).linearIndependent_restrict
    let chooseIdx : Bset → S := fun w =>
      ⟨Classical.choose (hBsub w.2),
        Finset.mem_image.mpr ⟨⟨w.1, (hBfin.mem_toFinset).mpr w.2⟩, Finset.mem_attach _ _, rfl⟩⟩
    have hchooseIdx : ∀ w : Bset, f (chooseIdx w).1 = w.1 := fun w =>
      (hchoose ⟨w.1, (hBfin.mem_toFinset).mpr w.2⟩).2
    let eSB : S ≃ Bset :=
      { toFun := fun s => ⟨f s.1, by
          rw [← hBfin.mem_toFinset]
          change f s.1 ∈ Bfin
          rw [← hS_img]
          exact Finset.mem_image_of_mem f s.2⟩
        invFun := chooseIdx
        left_inv := fun s => Subtype.ext (hfinj (chooseIdx _).2 s.2 (hchooseIdx _))
        right_inv := fun w => Subtype.ext (hchooseIdx w) }
    have hcomp : (fun s : S => f s.1) = (Subtype.val : Bset → _) ∘ eSB := rfl
    rw [hcomp]
    exact hindep_B.comp eSB eSB.injective
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro z ⟨s, rfl⟩
      exact cartesianSymmetrizer_tmul_singleCoordVec_mem X u₀ (hS_orb s.1 s.2)
    · have hsub_orb : singleCoordCyclicSubspace X j ≤ Submodule.span ℂ t := by
        rw [singleCoordCyclicSubspace_eq_cyclicSubspace,
          cyclicSubspace_eq_span_orbit X stdOneBasis hu₀ 0 j, Submodule.span_le]
        rintro z ⟨σ, rfl⟩
        exact Submodule.subset_span ⟨(σ : Equiv.Perm (Fin m)) j, ⟨σ, rfl⟩,
          by simp [f, stdCartVec_def, stdOneBasis_zero]⟩
      have hsub_B : Submodule.span ℂ t ≤ Submodule.span ℂ Bset :=
        Submodule.span_le.mpr
          ((linearIndepOn_empty ℂ id).subset_span_extend (Set.empty_subset t))
      have hrange_eq : (Set.range fun s : S => f s.1) = Bset := by
        have hcoe : (Bfin : Set (U ⊗[ℂ] PiLp 2 (fun _ : Fin m => ℂ))) = Bset :=
          hBfin.coe_toFinset
        rw [← hcoe, ← hS_img, Finset.coe_image, Set.image_eq_range]
        rfl
      rw [hrange_eq]
      exact le_trans hsub_orb hsub_B

/-- For $j \in \bar{\mathcal{D}}$ and nonzero $u_0 \in U$ in an irreducible representation
$\mathfrak{X}$, a chosen basis subset $\{j_1, \dots, j_{s_j}\} \subseteq \mathrm{Orb}_G(j)$ for the
generalized cyclic subspace. -/
noncomputable def cyclicOrbitBasisFinset (X : Representation ℂ G U)
    (u₀ : U) (j : Fin m) : Finset (Fin m) := by
  classical
  exact if h : ∃ S : Finset (Fin m),
      (∀ s ∈ S, s ∈ MulAction.orbit G j) ∧
      LinearIndependent ℂ (fun s : S =>
        cartesianSymmetrizer X ℂ (u₀ ⊗ₜ[ℂ] singleCoordVec (1 : ℂ) s.1)) ∧
      Submodule.span ℂ (Set.range fun s : S =>
        cartesianSymmetrizer X ℂ (u₀ ⊗ₜ[ℂ] singleCoordVec (1 : ℂ) s.1)) =
        singleCoordCyclicSubspace X j
    then Classical.choose h else ∅

private lemma cyclicOrbitBasisFinset_spec (X : Representation ℂ G U) [X.IsIrreducible]
    {u₀ : U} (hu₀ : u₀ ≠ 0) (j : Fin m) :
    (∀ s ∈ cyclicOrbitBasisFinset X u₀ j, s ∈ MulAction.orbit G j) ∧
      LinearIndependent ℂ (fun s : cyclicOrbitBasisFinset X u₀ j =>
        cartesianSymmetrizer X ℂ (u₀ ⊗ₜ[ℂ] singleCoordVec (1 : ℂ) s.1)) ∧
      Submodule.span ℂ (Set.range fun s : cyclicOrbitBasisFinset X u₀ j =>
        cartesianSymmetrizer X ℂ (u₀ ⊗ₜ[ℂ] singleCoordVec (1 : ℂ) s.1)) =
        singleCoordCyclicSubspace X j := by
  classical
  have hex := exists_cyclicOrbitBasisFinset X hu₀ j
  have hdef : cyclicOrbitBasisFinset X u₀ j = Classical.choose hex := by
    simp only [cyclicOrbitBasisFinset]
    exact dite_eq_left hex
  rw [hdef]
  exact Classical.choose_spec hex

/-- The basis index set
$\hat{\mathcal{D}} = \bigsqcup_{j \in \bar{\mathcal{D}}} \{j_1, \dots, j_{s_j}\}$
for the generalized Cartesian symmetry class $V^{\mathfrak{X}}(G)$. -/
noncomputable def symmClassBasisIndices (X : Representation ℂ G U)
    (u₀ : U) (D : Finset (Fin m)) : Finset (Fin m) :=
  (activeOrbitTransversal X D).biUnion (cyclicOrbitBasisFinset X u₀)

theorem symmClassBasisIndices_def (X : Representation ℂ G U)
    (u₀ : U) (D : Finset (Fin m)) :
    symmClassBasisIndices X u₀ D =
      (activeOrbitTransversal X D).biUnion (cyclicOrbitBasisFinset X u₀) :=
  rfl

private lemma disjoint_cyclicOrbitBasisFinset (X : Representation ℂ G U) [X.IsIrreducible]
    {u₀ : U} (hu₀ : u₀ ≠ 0) {D : Finset (Fin m)} (hD : IsOrbitTransversal G D) :
    (activeOrbitTransversal X D : Set (Fin m)).PairwiseDisjoint
      (cyclicOrbitBasisFinset X u₀) := by
  intro j₁ hj₁ j₂ hj₂ hne
  rw [Finset.mem_coe, mem_activeOrbitTransversal] at hj₁ hj₂
  change Disjoint (cyclicOrbitBasisFinset X u₀ j₁) (cyclicOrbitBasisFinset X u₀ j₂)
  rw [Finset.disjoint_left]
  intro s hs₁ hs₂
  have h1 := (cyclicOrbitBasisFinset_spec X hu₀ j₁).1 s hs₁
  have h2 := (cyclicOrbitBasisFinset_spec X hu₀ j₂).1 s hs₂
  have horb : j₁ ∈ MulAction.orbit G j₂ :=
    MulAction.mem_orbit_trans (MulAction.mem_orbit_symm.mp h1) h2
  exact hne (hD.2 j₁ hj₁.1 j₂ hj₂.1 horb)

/-- Cardinality of the basis index set $\hat{\mathcal{D}}$ equals the sum of ranks of the
stabilizer projections $T_j$ over $j \in \bar{\mathcal{D}}$. -/
theorem card_symmClassBasisIndices_eq [FiniteDimensional ℂ U]
    (X : Representation ℂ G U) [X.IsIrreducible]
    (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    {u₀ : U} (hu₀ : u₀ ≠ 0) {D : Finset (Fin m)} (hD : IsOrbitTransversal G D) :
    (symmClassBasisIndices X u₀ D).card =
      ∑ j ∈ activeOrbitTransversal X D,
        Module.finrank ℂ (LinearMap.range (stabilizerProj X j)) := by
  rw [symmClassBasisIndices_def,
    Finset.card_biUnion (disjoint_cyclicOrbitBasisFinset X hu₀ hD)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hspec := cyclicOrbitBasisFinset_spec X hu₀ j
  have hfin : Module.finrank ℂ (singleCoordCyclicSubspace X j) =
      (cyclicOrbitBasisFinset X u₀ j).card := by
    rw [← hspec.2.2, finrank_span_eq_card hspec.2.1, Fintype.card_coe]
  rw [← hfin, singleCoordCyclicSubspace_eq_cyclicSubspace,
    finrank_cyclicSubspace_eq_stabilizerProj X hX stdOneBasis 0 j]

/-- Character-inner-product formula for $|\hat{\mathcal{D}}|$:
$|\hat{\mathcal{D}}| = \sum_{j \in \bar{\mathcal{D}}} [\chi|_{G_j}, 1_{G_j}]$. -/
theorem card_symmClassBasisIndices_eq_sum_charInner [FiniteDimensional ℂ U]
    (X : Representation ℂ G U) [X.IsIrreducible]
    (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    {u₀ : U} (hu₀ : u₀ ≠ 0) {D : Finset (Fin m)} (hD : IsOrbitTransversal G D) :
    ((symmClassBasisIndices X u₀ D).card : ℂ) =
      ∑ j ∈ activeOrbitTransversal X D,
        charInnerSubgroup (MulAction.stabilizer G j) X.character 1 := by
  rw [card_symmClassBasisIndices_eq X hX hu₀ hD, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [finrank_range_stabilizerProj_eq X hX j, charInnerSubgroup_one_right]
  rfl

/-- Linear independence of the family $\{C_{\mathfrak{X}}(u_0 \otimes e_{ij}) \mid
1 \le i \le n,\ j \in \hat{\mathcal{D}}\}$ in $V^{\mathfrak{X}}(G)$. -/
theorem linearIndependent_symmClassBasis
    (X : Representation ℂ G U) [X.IsIrreducible]
    (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    {u₀ : U} (hu₀ : u₀ ≠ 0) (e : OrthonormalBasis (Fin n) ℂ V)
    {D : Finset (Fin m)} (hD : IsOrbitTransversal G D) :
    LinearIndependent ℂ (fun p : Fin n × symmClassBasisIndices X u₀ D =>
      (⟨cartesianSymmetrizer X V (u₀ ⊗ₜ[ℂ] stdCartVec e p.1 p.2.1),
        cartesianSymmetrizer_mem_symmClass X V _⟩ : symmClass X V)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc p₀
  rcases p₀ with ⟨i₀, s₀, hs₀⟩
  rw [symmClassBasisIndices_def, Finset.mem_biUnion] at hs₀
  rcases hs₀ with ⟨j₀, hj₀, hs₀j₀⟩
  have hsum0 :
      ∑ p : Fin n × symmClassBasisIndices X u₀ D,
        c p • cartesianSymmetrizer X V (u₀ ⊗ₜ[ℂ] stdCartVec e p.1 p.2.1) = 0 := by
    have hval := congrArg Subtype.val hc
    simpa [Submodule.coe_sum, SetLike.val_smul] using hval
  let w : Fin n → Fin m → U ⊗[ℂ] PiLp 2 (fun _ : Fin m => V) := fun i j =>
    ∑ s : cyclicOrbitBasisFinset X u₀ j,
      (if hmem : s.1 ∈ symmClassBasisIndices X u₀ D then c (i, ⟨s.1, hmem⟩) else 0) •
        cartesianSymmetrizer X V (u₀ ⊗ₜ[ℂ] stdCartVec e i s.1)
  have hw_mem : ∀ i j, w i j ∈ cyclicSubspace X e i j := by
    intro i j
    refine Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ ?_
    have hs_orb : s.1 ∈ MulAction.orbit G j :=
      (cyclicOrbitBasisFinset_spec X hu₀ j).1 s.1 s.2
    rw [cyclicSubspace_eq_of_mem_orbit X e i hs_orb]
    exact cartesianSymmetrizer_tmul_stdCartVec_mem_cyclicSubspace X e u₀ i s.1
  have hdecomp :
      (∑ p : Fin n × symmClassBasisIndices X u₀ D,
        c p • cartesianSymmetrizer X V (u₀ ⊗ₜ[ℂ] stdCartVec e p.1 p.2.1)) =
      ∑ i : Fin n, ∑ j ∈ activeOrbitTransversal X D, w i j := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hbi :
        (∑ s ∈ symmClassBasisIndices X u₀ D,
          (if hmem : s ∈ symmClassBasisIndices X u₀ D then c (i, ⟨s, hmem⟩) else 0) •
            cartesianSymmetrizer X V (u₀ ⊗ₜ[ℂ] stdCartVec e i s)) =
        ∑ j ∈ activeOrbitTransversal X D,
          ∑ s ∈ cyclicOrbitBasisFinset X u₀ j,
            (if hmem : s ∈ symmClassBasisIndices X u₀ D then c (i, ⟨s, hmem⟩) else 0) •
              cartesianSymmetrizer X V (u₀ ⊗ₜ[ℂ] stdCartVec e i s) :=
      Finset.sum_biUnion (disjoint_cyclicOrbitBasisFinset X hu₀ hD)
    have hleft :
        (∑ x : symmClassBasisIndices X u₀ D,
          c (i, x) • cartesianSymmetrizer X V (u₀ ⊗ₜ[ℂ] stdCartVec e i x.1)) =
        ∑ s ∈ symmClassBasisIndices X u₀ D,
          (if hmem : s ∈ symmClassBasisIndices X u₀ D then c (i, ⟨s, hmem⟩) else 0) •
            cartesianSymmetrizer X V (u₀ ⊗ₜ[ℂ] stdCartVec e i s) := by
      rw [← Finset.sum_coe_sort (symmClassBasisIndices X u₀ D)]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [x.2]
    rw [hleft, hbi]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (Finset.sum_coe_sort (cyclicOrbitBasisFinset X u₀ j)
      (fun s => (if hmem : s ∈ symmClassBasisIndices X u₀ D then c (i, ⟨s, hmem⟩) else 0) •
        cartesianSymmetrizer X V (u₀ ⊗ₜ[ℂ] stdCartVec e i s))).symm
  rw [hdecomp] at hsum0
  have hinner0 : ⟪w i₀ j₀, ∑ i : Fin n, ∑ j ∈ activeOrbitTransversal X D, w i j⟫_ℂ = 0 := by
    rw [hsum0, inner_zero_right]
  rw [inner_sum] at hinner0
  have hrow0 : ∀ i : Fin n,
      ⟪w i₀ j₀, ∑ j ∈ activeOrbitTransversal X D, w i j⟫_ℂ =
        if i = i₀ then ⟪w i₀ j₀, w i₀ j₀⟫_ℂ else 0 := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      rw [ite_eq_left rfl, inner_sum, Finset.sum_eq_single j₀
        (fun j hj hne => ?_) (fun hnot => absurd hj₀ hnot)]
      have hhorb : j ∉ MulAction.orbit G j₀ := fun horb =>
        hne (hD.2 j ((mem_activeOrbitTransversal X D j).mp hj).1
          j₀ ((mem_activeOrbitTransversal X D j₀).mp hj₀).1 horb)
      have horth := orthogonal_cyclicSubspace_of_not_mem_orbit X hX e i hhorb
      exact (Submodule.isOrtho_iff_inner_eq.mp horth) _ (hw_mem i j₀) _ (hw_mem i j)
    · rw [ite_eq_right hi, inner_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hi_mem : w i₀ j₀ ∈ rowSubspace X e i₀ := by
        rw [rowSubspace_eq_iSup_cyclicSubspace X e i₀]
        exact le_iSup (fun j => cyclicSubspace X e i₀ j) j₀ (hw_mem i₀ j₀)
      have hj_mem : w i j ∈ rowSubspace X e i := by
        rw [rowSubspace_eq_iSup_cyclicSubspace X e i]
        exact le_iSup (fun j => cyclicSubspace X e i j) j (hw_mem i j)
      exact (Submodule.isOrtho_iff_inner_eq.mp
        (orthogonal_rowSubspace X hX e (Ne.symm hi))) _ hi_mem _ hj_mem
  simp only [hrow0, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hinner0
  let z₀ : U ⊗[ℂ] PiLp 2 (fun _ : Fin m => ℂ) :=
    ∑ s : cyclicOrbitBasisFinset X u₀ j₀,
      (if hmem : s.1 ∈ symmClassBasisIndices X u₀ D then c (i₀, ⟨s.1, hmem⟩) else 0) •
        cartesianSymmetrizer X ℂ (u₀ ⊗ₜ[ℂ] singleCoordVec (1 : ℂ) s.1)
  have hmap : singleCoordTensorMap m e i₀ z₀ = w i₀ j₀ := by
    simp only [z₀, map_sum, map_smul, singleCoordTensorMap_comm_symmetrizer]
    rfl
  have hzero_map : singleCoordTensorMap m e i₀ z₀ = 0 := by
    rw [hmap]
    exact inner_self_eq_zero.mp hinner0
  have hz0_zero : z₀ = 0 := singleCoordTensorMap_injective m e i₀ hzero_map
  have hcoeff := Fintype.linearIndependent_iff.mp (cyclicOrbitBasisFinset_spec X hu₀ j₀).2.1
    (fun s : cyclicOrbitBasisFinset X u₀ j₀ =>
      if hmem : s.1 ∈ symmClassBasisIndices X u₀ D then c (i₀, ⟨s.1, hmem⟩) else 0)
    hz0_zero ⟨s₀, hs₀j₀⟩
  have hs0_mem : s₀ ∈ symmClassBasisIndices X u₀ D :=
    symmClassBasisIndices_def X u₀ D ▸ Finset.mem_biUnion.mpr ⟨j₀, hj₀, hs₀j₀⟩
  simpa [hs0_mem] using hcoeff

/-- The family $\{C_{\mathfrak{X}}(u_0 \otimes e_{ij}) \mid 1 \le i \le n,\
j \in \hat{\mathcal{D}}\}$ spans $V^{\mathfrak{X}}(G)$. -/
theorem span_symmClassBasis_eq_top [FiniteDimensional ℂ U]
    (X : Representation ℂ G U) [X.IsIrreducible]
    (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    {u₀ : U} (hu₀ : u₀ ≠ 0) (e : OrthonormalBasis (Fin n) ℂ V)
    {D : Finset (Fin m)} (hD : IsOrbitTransversal G D) :
    ⊤ ≤ Submodule.span ℂ (Set.range fun p : Fin n × symmClassBasisIndices X u₀ D =>
      (⟨cartesianSymmetrizer X V (u₀ ⊗ₜ[ℂ] stdCartVec e p.1 p.2.1),
        cartesianSymmetrizer_mem_symmClass X V _⟩ : symmClass X V)) := by
  let S : Submodule ℂ (symmClass X V) :=
    Submodule.span ℂ (Set.range fun p : Fin n × symmClassBasisIndices X u₀ D =>
      (⟨cartesianSymmetrizer X V (u₀ ⊗ₜ[ℂ] stdCartVec e p.1 p.2.1),
        cartesianSymmetrizer_mem_symmClass X V _⟩ : symmClass X V))
  have hSmap : symmClass X V ≤ S.map (symmClass X V).subtype := by
    conv_lhs => rw [← biSup_cyclicSubspace_eq_symmClass X hX e hD]
    refine iSup_le fun i => iSup₂_le fun j hj => ?_
    rw [← singleCoordCyclicSubspace_map_isometry X e i j, Submodule.map_le_iff_le_comap]
    intro z hz
    rw [← (cyclicOrbitBasisFinset_spec X hu₀ j).2.2] at hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨s, hs⟩, rfl⟩ := hy
      have hsD : s ∈ symmClassBasisIndices X u₀ D :=
        symmClassBasisIndices_def X u₀ D ▸ Finset.mem_biUnion.mpr ⟨j, hj, hs⟩
      change singleCoordTensorMap m e i
        (cartesianSymmetrizer X ℂ (u₀ ⊗ₜ[ℂ] singleCoordVec (1 : ℂ) s)) ∈
        S.map (symmClass X V).subtype
      rw [singleCoordTensorMap_comm_symmetrizer]
      refine ⟨⟨cartesianSymmetrizer X V (u₀ ⊗ₜ[ℂ] stdCartVec e i s),
        cartesianSymmetrizer_mem_symmClass X V _⟩, Submodule.subset_span ⟨(i, ⟨s, hsD⟩), rfl⟩,
        rfl⟩
    | zero => simp
    | add x y _ _ hx hy =>
      rw [Submodule.mem_comap, map_add]
      exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      rw [Submodule.mem_comap, map_smul]
      exact Submodule.smul_mem _ c hx
  rintro ⟨z, hz⟩ -
  obtain ⟨⟨w, hw⟩, hwS, heq⟩ := hSmap hz
  have heq' : (⟨w, hw⟩ : symmClass X V) = ⟨z, hz⟩ := Subtype.ext heq
  rwa [← heq']

/-- The explicit basis $\{C_{\mathfrak{X}}(u_0 \otimes e_{ij}) \mid 1 \le i \le n,\ j \in
\hat{\mathcal{D}}\}$ of the generalized Cartesian symmetry class $V^{\mathfrak{X}}(G)$. -/
noncomputable def symmClassBasis [FiniteDimensional ℂ U]
    (X : Representation ℂ G U) [X.IsIrreducible]
    (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    {u₀ : U} (hu₀ : u₀ ≠ 0) (e : OrthonormalBasis (Fin n) ℂ V)
    {D : Finset (Fin m)} (hD : IsOrbitTransversal G D) :
    Module.Basis (Fin n × symmClassBasisIndices X u₀ D) ℂ (symmClass X V) :=
  Module.Basis.mk (linearIndependent_symmClassBasis X hX hu₀ e hD)
    (span_symmClassBasis_eq_top X hX hu₀ e hD)

@[simp]
theorem symmClassBasis_apply [FiniteDimensional ℂ U]
    (X : Representation ℂ G U) [X.IsIrreducible]
    (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    {u₀ : U} (hu₀ : u₀ ≠ 0) (e : OrthonormalBasis (Fin n) ℂ V)
    {D : Finset (Fin m)} (hD : IsOrbitTransversal G D)
    (p : Fin n × symmClassBasisIndices X u₀ D) :
    (symmClassBasis X hX hu₀ e hD p : U ⊗[ℂ] PiLp 2 (fun _ : Fin m => V)) =
      cartesianSymmetrizer X V (u₀ ⊗ₜ[ℂ] stdCartVec e p.1 p.2.1) := by
  rw [symmClassBasis, Module.Basis.coe_mk]

/-- Dimension formula $\dim V^{\mathfrak{X}}(G) = (\dim V)|\hat{\mathcal{D}}|$. -/
theorem finrank_symmClass_eq_finrank_mul_card [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    (X : Representation ℂ G U) [X.IsIrreducible]
    (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    {u₀ : U} (hu₀ : u₀ ≠ 0) {D : Finset (Fin m)} (hD : IsOrbitTransversal G D) :
    Module.finrank ℂ (symmClass X V) =
      Module.finrank ℂ V * (symmClassBasisIndices X u₀ D).card := by
  let e := stdOrthonormalBasis ℂ V
  rw [Module.finrank_eq_card_basis (symmClassBasis X hX hu₀ e hD), Fintype.card_prod,
    Fintype.card_fin, Fintype.card_coe]

/-- Character-sum dimension formula
$\dim V^{\mathfrak{X}}(G) = (\dim V) \sum_{j \in \bar{\mathcal{D}}} [\chi|_{G_j}, 1_{G_j}]$. -/
theorem finrank_symmClass_eq_sum [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    (X : Representation ℂ G U) [X.IsIrreducible]
    (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    {D : Finset (Fin m)} (hD : IsOrbitTransversal G D) :
    (Module.finrank ℂ (symmClass X V) : ℂ) =
      (Module.finrank ℂ V : ℂ) *
        ∑ j ∈ activeOrbitTransversal X D,
          charInnerSubgroup (MulAction.stabilizer G j) X.character 1 := by
  obtain ⟨u₀, hu₀⟩ := exists_ne_zero_of_isIrreducible X
  rw [finrank_symmClass_eq_finrank_mul_card X hX hu₀ hD, Nat.cast_mul,
    card_symmClassBasisIndices_eq_sum_charInner X hX hu₀ hD]

/-- For a 1-dimensional unitary representation ($\dim U = 1$) and $j \in \Omega$, the generalized
cyclic subspace $V_{ij}^{\mathfrak{X}}(G)$ has dimension $1$. -/
theorem finrank_cyclicSubspace_eq_one_of_finrank_eq_one [FiniteDimensional ℂ U]
    (X : Representation ℂ G U) (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    (hU : Module.finrank ℂ U = 1) (e : OrthonormalBasis (Fin n) ℂ V)
    (i : Fin n) {j : Fin m} (hj : j ∈ nonvanishingOrbitIndices X) :
    Module.finrank ℂ (cyclicSubspace X e i j) = 1 := by
  rw [finrank_cyclicSubspace_eq_stabilizerProj X hX e i j]
  have hle : Module.finrank ℂ (LinearMap.range (stabilizerProj X j)) ≤ 1 := by
    rw [← hU]
    exact Submodule.finrank_le (LinearMap.range (stabilizerProj X j))
  have hne : LinearMap.range (stabilizerProj X j) ≠ ⊥ := by
    rw [ne_eq, LinearMap.range_eq_bot]
    exact (mem_nonvanishingOrbitIndices X j).mp hj
  have hnt : Nontrivial (LinearMap.range (stabilizerProj X j)) :=
    Submodule.nontrivial_iff_ne_bot.mpr hne
  have hpos : 0 < Module.finrank ℂ (LinearMap.range (stabilizerProj X j)) :=
    Module.finrank_pos_iff.mpr hnt
  omega

/-- Every 1-dimensional representation is irreducible. -/
theorem isIrreducible_of_finrank_eq_one [FiniteDimensional ℂ U]
    (X : Representation ℂ G U) (hU : Module.finrank ℂ U = 1) :
    X.IsIrreducible := by
  have hntU : Nontrivial U := Module.nontrivial_of_finrank_eq_succ hU
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : U)
  have hntSub : Nontrivial (Subrepresentation X) :=
    ⟨⟨⊥, ⊤, fun h => by
      have h1 : u₀ ∈ (⊤ : Subrepresentation X) := trivial
      rw [← h] at h1
      exact hu₀ h1⟩⟩
  refine @IsSimpleOrder.mk (Subrepresentation X) inferInstance inferInstance hntSub fun S => ?_
  let S' : Submodule ℂ U := S.toSubmodule
  have hle : Module.finrank ℂ S' ≤ 1 := hU ▸ Submodule.finrank_le S'
  have hcases : Module.finrank ℂ S' = 0 ∨ Module.finrank ℂ S' = 1 := by omega
  rcases hcases with h0 | h1
  · left
    ext x
    change x ∈ S' ↔ x ∈ (⊥ : Submodule ℂ U)
    rw [Submodule.finrank_eq_zero.mp h0]
  · right
    ext x
    change x ∈ S' ↔ x ∈ (⊤ : Submodule ℂ U)
    rw [Submodule.eq_top_of_finrank_eq (h1.trans hU.symm)]

private lemma pairwise_inner_symmClassOneDim
    (X : Representation ℂ G U) (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    (u₀ : U) (e : OrthonormalBasis (Fin n) ℂ V)
    {D : Finset (Fin m)} (hD : IsOrbitTransversal G D) :
    Pairwise fun p q : Fin n × activeOrbitTransversal X D =>
      ⟪(⟨cartesianSymmetrizer X V (u₀ ⊗ₜ[ℂ] stdCartVec e p.1 p.2.1),
          cartesianSymmetrizer_mem_symmClass X V _⟩ : symmClass X V),
       (⟨cartesianSymmetrizer X V (u₀ ⊗ₜ[ℂ] stdCartVec e q.1 q.2.1),
          cartesianSymmetrizer_mem_symmClass X V _⟩ : symmClass X V)⟫_ℂ = 0 := by
  rintro ⟨i₁, j₁, hj₁⟩ ⟨i₂, j₂, hj₂⟩ hpq
  change ⟪cartesianSymmetrizer X V (u₀ ⊗ₜ[ℂ] stdCartVec e i₁ j₁),
    cartesianSymmetrizer X V (u₀ ⊗ₜ[ℂ] stdCartVec e i₂ j₂)⟫_ℂ = 0
  by_cases hi : i₁ = i₂
  · subst hi
    have hjne : j₁ ≠ j₂ := fun h => hpq (Prod.ext rfl (Subtype.ext h))
    have hhorb : j₂ ∉ MulAction.orbit G j₁ := fun horb =>
      hjne.symm (hD.2 j₂ ((mem_activeOrbitTransversal X D j₂).mp hj₂).1
        j₁ ((mem_activeOrbitTransversal X D j₁).mp hj₁).1 horb)
    have hsub := orthogonal_cyclicSubspace_of_not_mem_orbit X hX e i₁ hhorb
    exact (Submodule.isOrtho_iff_inner_eq.mp hsub) _
      (cartesianSymmetrizer_tmul_stdCartVec_mem_cyclicSubspace X e u₀ i₁ j₁) _
      (cartesianSymmetrizer_tmul_stdCartVec_mem_cyclicSubspace X e u₀ i₁ j₂)
  · have hsub := orthogonal_rowSubspace X hX e hi
    exact (Submodule.isOrtho_iff_inner_eq.mp hsub) _
      (Submodule.subset_span ⟨u₀, j₁, rfl⟩) _
      (Submodule.subset_span ⟨u₀, j₂, rfl⟩)

private lemma symmClassOneDim_ne_zero [FiniteDimensional ℂ U]
    (X : Representation ℂ G U) (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    (hU : Module.finrank ℂ U = 1) {u₀ : U} (hu₀ : u₀ ≠ 0)
    (e : OrthonormalBasis (Fin n) ℂ V) {D : Finset (Fin m)} :
    ∀ p : Fin n × activeOrbitTransversal X D,
      (⟨cartesianSymmetrizer X V (u₀ ⊗ₜ[ℂ] stdCartVec e p.1 p.2.1),
        cartesianSymmetrizer_mem_symmClass X V _⟩ : symmClass X V) ≠ 0 := by
  rintro ⟨i, j, hj⟩ h0
  have hval : cartesianSymmetrizer X V (u₀ ⊗ₜ[ℂ] stdCartVec e i j) = 0 :=
    congrArg Subtype.val h0
  rw [cartesianSymmetrizer_stdCartVec_eq_zero_iff X hX] at hval
  have hjΩ : stabilizerProj X j ≠ 0 :=
    (mem_nonvanishingOrbitIndices X j).mp ((mem_activeOrbitTransversal X D j).mp hj).2
  apply hjΩ
  ext w
  have hw : w ∈ Submodule.span ℂ {u₀} := by
    have htop : Submodule.span ℂ {u₀} = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hu₀).trans hU.symm)
    exact htop ▸ trivial
  rw [Submodule.mem_span_singleton] at hw
  rcases hw with ⟨c, rfl⟩
  simp [map_smul, hval]

/-- Linear independence of the family $\{C_{\mathfrak{X}}(u_0 \otimes e_{ij}) \mid
1 \le i \le n,\ j \in \bar{D}\}$ when $\dim U = 1$. -/
theorem linearIndependent_symmClassOneDim [FiniteDimensional ℂ U]
    (X : Representation ℂ G U) (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    (hU : Module.finrank ℂ U = 1) {u₀ : U} (hu₀ : u₀ ≠ 0)
    (e : OrthonormalBasis (Fin n) ℂ V) {D : Finset (Fin m)} (hD : IsOrbitTransversal G D) :
    LinearIndependent ℂ (fun p : Fin n × activeOrbitTransversal X D =>
      (⟨cartesianSymmetrizer X V (u₀ ⊗ₜ[ℂ] stdCartVec e p.1 p.2.1),
        cartesianSymmetrizer_mem_symmClass X V _⟩ : symmClass X V)) := by
  let v : Fin n × activeOrbitTransversal X D → symmClass X V := fun p =>
    ⟨cartesianSymmetrizer X V (u₀ ⊗ₜ[ℂ] stdCartVec e p.1 p.2.1),
      cartesianSymmetrizer_mem_symmClass X V _⟩
  have horth : Pairwise fun p q => ⟪v p, v q⟫_ℂ = 0 :=
    pairwise_inner_symmClassOneDim X hX u₀ e hD
  have hnz : ∀ p, v p ≠ 0 := symmClassOneDim_ne_zero X hX hU hu₀ e
  rw [Fintype.linearIndependent_iff]
  intro c hc p
  have h0 : ⟪v p, ∑ q, c q • v q⟫_ℂ = 0 := by rw [hc, inner_zero_right]
  rw [inner_sum, Finset.sum_eq_single p
    (fun q _ hqp => by rw [inner_smul_right, horth hqp.symm, mul_zero])
    (fun hnot => absurd (Finset.mem_univ p) hnot),
    inner_smul_right, mul_eq_zero] at h0
  rcases h0 with hc0 | hinner
  · exact hc0
  · exact absurd (inner_self_eq_zero.mp hinner) (hnz p)

/-- Spanning property of $\{C_{\mathfrak{X}}(u_0 \otimes e_{ij}) \mid
1 \le i \le n,\ j \in \bar{D}\}$ for $V^{\mathfrak{X}}(G)$ when $\dim U = 1$. -/
theorem span_symmClassOneDim_eq_top [FiniteDimensional ℂ U]
    (X : Representation ℂ G U) (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    (hU : Module.finrank ℂ U = 1) {u₀ : U} (hu₀ : u₀ ≠ 0)
    (e : OrthonormalBasis (Fin n) ℂ V) {D : Finset (Fin m)} (hD : IsOrbitTransversal G D) :
    ⊤ ≤ Submodule.span ℂ (Set.range fun p : Fin n × activeOrbitTransversal X D =>
      (⟨cartesianSymmetrizer X V (u₀ ⊗ₜ[ℂ] stdCartVec e p.1 p.2.1),
        cartesianSymmetrizer_mem_symmClass X V _⟩ : symmClass X V)) := by
  let _ : Module.Finite ℂ V := Module.Finite.of_basis e.toBasis
  let v : Fin n × activeOrbitTransversal X D → symmClass X V := fun p =>
    ⟨cartesianSymmetrizer X V (u₀ ⊗ₜ[ℂ] stdCartVec e p.1 p.2.1),
      cartesianSymmetrizer_mem_symmClass X V _⟩
  have hnz : ∀ p, v p ≠ 0 := symmClassOneDim_ne_zero X hX hU hu₀ e
  let S : Submodule ℂ (symmClass X V) := Submodule.span ℂ (Set.range v)
  have hSmap : symmClass X V ≤ S.map (symmClass X V).subtype := by
    conv_lhs => rw [← biSup_cyclicSubspace_eq_symmClass X hX e hD]
    refine iSup_le fun i => iSup₂_le fun j hj => ?_
    have hdim1 : Module.finrank ℂ (cyclicSubspace X e i j) = 1 :=
      finrank_cyclicSubspace_eq_one_of_finrank_eq_one X hX hU e i
        ((mem_activeOrbitTransversal X D j).mp hj).2
    have hmem : (v (i, ⟨j, hj⟩) : U ⊗[ℂ] PiLp 2 (fun _ : Fin m => V)) ∈
        cyclicSubspace X e i j :=
      cartesianSymmetrizer_tmul_stdCartVec_mem_cyclicSubspace X e u₀ i j
    have hvne : (v (i, ⟨j, hj⟩) : U ⊗[ℂ] PiLp 2 (fun _ : Fin m => V)) ≠ 0 :=
      fun h => hnz (i, ⟨j, hj⟩) (Subtype.ext h)
    let W₀ : Submodule ℂ (cyclicSubspace X e i j) := ℂ ∙ ⟨_, hmem⟩
    have hW0_ne : (⟨_, hmem⟩ : cyclicSubspace X e i j) ≠ 0 :=
      fun h => hvne (congrArg Subtype.val h)
    have hW0_top : W₀ = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hW0_ne).trans hdim1.symm)
    intro z hz
    have hzW : (⟨z, hz⟩ : cyclicSubspace X e i j) ∈ W₀ := hW0_top ▸ trivial
    rw [Submodule.mem_span_singleton] at hzW
    rcases hzW with ⟨c, hc⟩
    have hz_eq : z = c • (v (i, ⟨j, hj⟩) : U ⊗[ℂ] PiLp 2 (fun _ : Fin m => V)) :=
      (congrArg Subtype.val hc).symm
    rw [hz_eq]
    exact ⟨c • v (i, ⟨j, hj⟩), Submodule.smul_mem _ c (Submodule.subset_span ⟨(i, ⟨j, hj⟩), rfl⟩),
      rfl⟩
  rintro ⟨z, hz⟩ -
  obtain ⟨⟨w, hw⟩, hwS, heq⟩ := hSmap hz
  have heq' : (⟨w, hw⟩ : symmClass X V) = ⟨z, hz⟩ := Subtype.ext heq
  rwa [← heq']

/-- For a 1-dimensional unitary representation ($\dim U = 1$), any nonzero $u_0 \in U$, any
orthonormal basis $\{e_1, \dots, e_n\}$ of $V$, and any orbit transversal $D$, the vectors
$\{C_{\mathfrak{X}}(u_0 \otimes e_{ij}) \mid 1 \le i \le n,\ j \in \bar{D}\}$ form a basis of
$V^{\mathfrak{X}}(G)$. -/
noncomputable def symmClassOrthogonalBasisOfFinrankEqOne [FiniteDimensional ℂ U]
    (X : Representation ℂ G U) (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    (hU : Module.finrank ℂ U = 1) {u₀ : U} (hu₀ : u₀ ≠ 0)
    (e : OrthonormalBasis (Fin n) ℂ V) {D : Finset (Fin m)} (hD : IsOrbitTransversal G D) :
    Module.Basis (Fin n × activeOrbitTransversal X D) ℂ (symmClass X V) :=
  Module.Basis.mk (linearIndependent_symmClassOneDim X hX hU hu₀ e hD)
    (span_symmClassOneDim_eq_top X hX hU hu₀ e hD)

@[simp]
theorem symmClassOrthogonalBasisOfFinrankEqOne_apply [FiniteDimensional ℂ U]
    (X : Representation ℂ G U) (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    (hU : Module.finrank ℂ U = 1) {u₀ : U} (hu₀ : u₀ ≠ 0)
    (e : OrthonormalBasis (Fin n) ℂ V) {D : Finset (Fin m)} (hD : IsOrbitTransversal G D)
    (p : Fin n × activeOrbitTransversal X D) :
    (symmClassOrthogonalBasisOfFinrankEqOne X hX hU hu₀ e hD p :
        U ⊗[ℂ] PiLp 2 (fun _ : Fin m => V)) =
      cartesianSymmetrizer X V (u₀ ⊗ₜ[ℂ] stdCartVec e p.1 p.2.1) := by
  rw [symmClassOrthogonalBasisOfFinrankEqOne, Module.Basis.coe_mk]

/-- Pairwise orthogonality of `symmClassOrthogonalBasisOfFinrankEqOne`. -/
theorem inner_symmClassOrthogonalBasisOfFinrankEqOne_eq_zero [FiniteDimensional ℂ U]
    (X : Representation ℂ G U) (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    (hU : Module.finrank ℂ U = 1) {u₀ : U} (hu₀ : u₀ ≠ 0)
    (e : OrthonormalBasis (Fin n) ℂ V) {D : Finset (Fin m)} (hD : IsOrbitTransversal G D) :
    Pairwise fun p q : Fin n × activeOrbitTransversal X D =>
      ⟪symmClassOrthogonalBasisOfFinrankEqOne X hX hU hu₀ e hD p,
       symmClassOrthogonalBasisOfFinrankEqOne X hX hU hu₀ e hD q⟫_ℂ = 0 := by
  intro p q hpq
  have horth := pairwise_inner_symmClassOneDim X hX u₀ e hD hpq
  simpa [Submodule.coe_inner, symmClassOrthogonalBasisOfFinrankEqOne_apply] using horth

end DimensionAndBasis

section OBRepresentation

universe u w

/-- A unitary representation $\mathfrak{X}$ of $G$ over $U$ is an *o.b.-representation* if for
every finite-dimensional unitary space $V$ and every orthonormal basis $\{e_1, \dots, e_n\}$ of $V$,
there exist an orthonormal basis $\{u_1, \dots, u_r\}$ of $U$ and an orthogonal basis of
$V^{\mathfrak{X}}(G)$ consisting of generalized Cartesian standard symmetrized vectors
$C_{\mathfrak{X}}(u_k \otimes e_{ij})$. -/
def IsOBRepresentation {m : ℕ} {G : Subgroup (Equiv.Perm (Fin m))}
    {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (X : Representation ℂ G U) : Prop :=
  ∀ (V : Type w) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {n : ℕ} (e : OrthonormalBasis (Fin n) ℂ V),
    ∃ (r : ℕ) (u : OrthonormalBasis (Fin r) ℂ U)
      (S : Finset (Fin r × Fin n × Fin m))
      (b : Module.Basis S ℂ (symmClass X V)),
      (∀ p : S, (b p : U ⊗[ℂ] PiLp 2 (fun _ : Fin m => V)) =
        cartesianSymmetrizer X V (u p.1.1 ⊗ₜ[ℂ] stdCartVec e p.1.2.1 p.1.2.2)) ∧
      Pairwise fun p q : S => ⟪b p, b q⟫_ℂ = 0

/-- Every 1-dimensional unitary representation ($\dim U = 1$) is an o.b.-representation:
$\{C_{\mathfrak{X}}(u_1 \otimes e_{ij}) \mid 1 \le i \le n,\ j \in \bar{\mathcal{D}}\}$ is an
orthogonal basis of $V^{\mathfrak{X}}(G)$. -/
theorem isOBRepresentation_of_finrank_eq_one {m : ℕ} {G : Subgroup (Equiv.Perm (Fin m))}
    {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
    (X : Representation ℂ G U) (hX : ∀ σ u v, ⟪X σ u, X σ v⟫_ℂ = ⟪u, v⟫_ℂ)
    (hU : Module.finrank ℂ U = 1) :
    IsOBRepresentation.{u, w} X := by
  classical
  intro V _ _ _ n e
  let u : OrthonormalBasis (Fin 1) ℂ U := (stdOrthonormalBasis ℂ U).reindex (finCongr hU)
  have hu₀ : u 0 ≠ 0 := by
    intro h0
    have h1 := u.inner_eq_ite 0 0
    simp [h0] at h1
  let D := canonicalOrbitTransversal G
  have hD := isOrbitTransversal_canonicalOrbitTransversal G
  let Dbar := activeOrbitTransversal X D
  let f : Fin n × Dbar → Fin 1 × Fin n × Fin m := fun p => (0, p.1, p.2.1)
  let S : Finset (Fin 1 × Fin n × Fin m) := (Finset.univ : Finset (Fin n × Dbar)).image f
  let eEquiv : (Fin n × Dbar) ≃ S :=
    { toFun := fun p => ⟨f p, Finset.mem_image_of_mem f (Finset.mem_univ p)⟩
      invFun := fun x => (x.1.2.1, ⟨x.1.2.2, by
        rcases Finset.mem_image.mp x.2 with ⟨⟨i', j', hj'⟩, _, hp⟩
        exact (congrArg (fun q => q.2.2) hp) ▸ hj'⟩)
      left_inv := fun ⟨i, j, hj⟩ => rfl
      right_inv := fun ⟨⟨k, i, j⟩, hx⟩ => by
        rcases Finset.mem_image.mp hx with ⟨⟨i', j', hj'⟩, _, hp⟩
        have hk : k = 0 := (congrArg Prod.fst hp).symm
        have hi : i = i' := (congrArg (fun q => q.2.1) hp).symm
        have hj : j = j' := (congrArg (fun q => q.2.2) hp).symm
        subst hk hi hj
        rfl }
  let b₀ := symmClassOrthogonalBasisOfFinrankEqOne X hX hU hu₀ e hD
  let b : Module.Basis S ℂ (symmClass X V) := b₀.reindex eEquiv
  refine ⟨1, u, S, b, fun p => ?_, fun p q hpq => ?_⟩
  · have hb : b p = b₀ (eEquiv.symm p) := Module.Basis.reindex_apply b₀ eEquiv p
    rw [hb, symmClassOrthogonalBasisOfFinrankEqOne_apply]
    have h0 : p.1.1 = 0 := by
      rcases Finset.mem_image.mp p.2 with ⟨⟨i', j', hj'⟩, _, hp⟩
      exact (congrArg Prod.fst hp).symm
    have h1 : (eEquiv.symm p).1 = p.1.2.1 := rfl
    have h2 : (eEquiv.symm p).2.1 = p.1.2.2 := rfl
    rw [h0, h1, h2]
  · have hbp : b p = b₀ (eEquiv.symm p) := Module.Basis.reindex_apply b₀ eEquiv p
    have hbq : b q = b₀ (eEquiv.symm q) := Module.Basis.reindex_apply b₀ eEquiv q
    dsimp only
    rw [hbp, hbq]
    exact inner_symmClassOrthogonalBasisOfFinrankEqOne_eq_zero X hX hU hu₀ e hD
      (eEquiv.symm.injective.ne hpq)

end OBRepresentation

end Papers.arxiv_2304_11917
